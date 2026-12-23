import Monitoring.SelectionOccupation

/-! Operator norm, normalization, and passage from approximants to records. -/
noncomputable section
namespace Monitoring.Frame
open Filter Topology Matrix Set MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D]

def hilbert : Rows D ℂ ≃ₗ[ℂ] (EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D) :=
  ((Matrix.ofLinearEquiv ℂ).trans Matrix.toEuclideanLin).trans LinearMap.toContinuousLinearMap

def scale (M : Rows D ℂ) : ℝ := ‖hilbert M‖

theorem continuous_scale : Continuous (scale (D := D)) :=
  (hilbert (D := D)).toLinearMap.continuous_of_finiteDimensional.norm

theorem scale_ne {M : Rows D ℂ} (h : M ≠ 0) : (scale M : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ((map_ne_zero_iff _ hilbert.injective).mpr h))

def normalized (M : Rows D ℂ) : Rows D ℂ := fun i j => M i j / (scale M : ℂ)

theorem norm_cont_at {M : Rows D ℂ} (h : M ≠ 0) : ContinuousAt normalized M := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have hc : Continuous (fun N : Rows D ℂ => N i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact hc.continuousAt.div
    (Complex.continuous_ofReal.comp (continuous_scale (D := D))).continuousAt (scale_ne h)

theorem norm_measurable : Measurable (normalized (D := D)) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).div
    (Complex.continuous_ofReal.comp continuous_scale).measurable

variable {k : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (W : I → Operator (Occ k))

def admits : Set (Rows (Occ k) ℂ) :=
  {M | ∃ t : Parameters W, Matrix.of M = (scale M : ℂ) • normal W t}

theorem normalize_form {M : Rows (Occ k) ℂ} (hn : M ≠ 0) (t : Parameters W) :
    Matrix.of M = (scale M : ℂ) • normal W t ↔ entries W t = normalized M := by
  constructor
  · intro h
    funext i j
    apply (eq_div_iff (scale_ne hn)).2
    change normal W t i j * (scale M : ℂ) = Matrix.of M i j
    rw [h,Matrix.smul_apply,smul_eq_mul,mul_comm]
  intro h
  ext i j
  have e := (eq_div_iff (scale_ne hn)).mp (show entries W t i j =
    M i j / (scale M : ℂ) from congrFun (congrFun h i) j)
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  exact e.symm

theorem norm_mem {M : Rows (Occ k) ℂ} (hn : M ≠ 0) (hc : M ∈ closure (admits W)) :
    normalized M ∈ range (entries W) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hc
  apply (closed_forms W).mem_of_tendsto ((norm_cont_at hn).tendsto.comp ht)
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hn)] with n h
  obtain ⟨t,et⟩ := hf n
  exact ⟨t,(normalize_form W h t).mp et⟩

end Monitoring.Frame
