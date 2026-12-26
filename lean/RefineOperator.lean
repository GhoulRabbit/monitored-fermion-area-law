import RefineVariable

/-! # The least admissible matrix cap is the measurable Euclidean operator norm. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate
variable {F G : ℝ → Mat k} {f g : ℝ → ℂ} {B : ℝ} {I : Type*}
variable {b c : ℝ → ℝ}

def opSize (A : Mat k) : ℝ := Frame.scale (rowsOf A)

theorem opSize_nonneg (A : Mat k) : 0 ≤ opSize A :=
  norm_nonneg (Frame.hilbert (rowsOf A))

theorem opSize_measurable (hm : entrywise K) : Measurable (fun t => opSize (K t)) :=
  Frame.continuous_scale.measurable.comp (Approximation.row_measurable hm)

theorem euclidean_squared (x : EuclideanSpace ℂ (Occ k)) :
    ‖x‖ ^ 2 = squareMass (fun i => x i) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [squareMass,Complex.normSq_eq_norm_sq]

theorem opSize_cap (A : Mat k) : normCap A (opSize A) := by
  refine ⟨opSize_nonneg A,fun x => ?_⟩
  let L := Frame.hilbert (rowsOf A)
  let v := (WithLp.equiv 2 (Occ k → ℂ)).symm x
  have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
  rw [mul_pow,euclidean_squared,euclidean_squared] at h
  exact h

theorem cap_iff_opSize {A : Mat k} : normCap A B ↔ opSize A ≤ B := by
  constructor
  · intro hp
    apply (Frame.hilbert (rowsOf A)).opNorm_le_bound hp.1
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg hp.1 (norm_nonneg _))
    rw [mul_pow,euclidean_squared,euclidean_squared]
    exact hp.2 (fun i => x i)
  intro hp
  refine ⟨(opSize_nonneg A).trans hp,fun x => ((opSize_cap A).2 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (opSize_nonneg A) hp 2) (mass_zero_le _)

theorem opSize_integrable (hm : entrywise F) (hb : ∀ t, normCap (F t) B) (u v : ℝ) :
    IntervalIntegrable (fun t => opSize (F t)) volume u v :=
  interval_bounded (B:=B) (opSize_measurable hm).aestronglyMeasurable
    (fun t => by rw [Real.norm_of_nonneg (opSize_nonneg _)]; exact cap_iff_opSize.mp (hb t)) u v

theorem opSize_sq_integrable (hm : entrywise F) (hb : ∀ t, normCap (F t) B) (u v : ℝ) :
    IntervalIntegrable (fun t => opSize (F t)^2) volume u v :=
  interval_bounded (B:=B^2) ((opSize_measurable hm).pow_const 2).aestronglyMeasurable
    (fun t => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (opSize_nonneg _) (cap_iff_opSize.mp (hb t)) 2) u v

theorem opSize_mean (hm : entrywise F) (hb : ∀ t, normCap (F t) B) (u v : ℝ) :
    opSize (mean F u v) ≤ avg (fun t => opSize (F t)) u v :=
  cap_iff_opSize.mp <| mean_control (locInt_of_cap hm hb) (fun t => opSize_cap (F t))
    (opSize_integrable hm hb) u v


end Monitoring.Refine
