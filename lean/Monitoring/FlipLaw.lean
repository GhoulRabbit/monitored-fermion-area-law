import Monitoring.FlipTransfer

/-! A trace-preserving instrument induces a probability measure for every
normalized purification, without a separate almost-sure assumption. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip MeasureTheory
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) E ℂ} {e b T : ℝ}

open scoped ENNReal

def complete (ξ : Measure Ω) (K : Ω → Mat k) : Prop :=
  entrywise K ∧ ∀ i j, Integrable (fun ω => ((K ω)ᴴ * K ω) i j) ξ ∧
    (∫ ω, ((K ω)ᴴ * K ω) i j ∂ξ) = (1 : Mat k) i j

theorem complete.value (h : complete ξ K) (H : Mat k) :
    Integrable (Monitoring.mass K H) ξ ∧
    (∫ ω, Monitoring.mass K H ω ∂ξ) = H.trace.re := by
  let f := fun i j ω => ((K ω)ᴴ * K ω) i j * H j i
  have each (i j : Occ k) : Integrable (f i j) ξ := (h.2 i j).1.mul_const _
  have row (i : Occ k) : Integrable (fun ω => ∑ j, f i j ω) ξ :=
    integrable_finset_sum _ fun j _ => each i j
  have all : Integrable (fun ω => ∑ i, ∑ j, f i j ω) ξ :=
    integrable_finset_sum _ fun i _ => row i
  have id : Monitoring.mass K H = fun ω => (∑ i, ∑ j, f i j ω).re := by
    funext ω
    rw [Monitoring.mass,trace_mul_cycle,Matrix.trace]
    simp only [Matrix.diag_apply,Matrix.mul_apply,f]
  have calcInt : (∫ ω, ∑ i, ∑ j, f i j ω ∂ξ) = H.trace := by
    rw [integral_finset_sum _ fun i _ => row i,← Matrix.one_mul H,Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => each i j,Matrix.diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [show f i j = (fun ω => ((K ω)ᴴ * K ω) i j * H j i) from rfl,
      integral_mul_const,(h.2 i j).2]
  rw [id]
  refine ⟨all.re,?_⟩
  exact (integral_re all).trans (congrArg Complex.re calcInt)

theorem complete.bound (h : complete ξ K) : recordedBound ξ K 1 := by
  refine ⟨h.1, fun H _ => ⟨(h.value H).1,?_⟩⟩
  rw [(h.value H).2,one_mul]

theorem complete.probability (h : complete ξ K) (hx : probabilityWeight X = 1) :
    IsProbabilityMeasure (bornMeasure ξ (fun ω => K ω * X)) := by
  have a := h.value (X * Xᴴ)
  have he : Monitoring.mass K (X * Xᴴ) = fun ω => probabilityWeight (K ω * X) := by
    funext ω
    simp only [Monitoring.mass,probabilityWeight,conjTranspose_mul,Matrix.mul_assoc]
  rw [he,← probabilityWeight,hx] at a
  constructor
  rw [bornMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal a.1
      (Filter.Eventually.of_forall fun _ => Monitoring.weight_nn _),a.2,ENNReal.ofReal_one]

end Monitoring.Sector
