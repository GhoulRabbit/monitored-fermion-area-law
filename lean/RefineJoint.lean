import RefineOperator

/-! # No loss in a pointwise joint quadratic budget under interval averaging. -/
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

theorem opSize_sq_mean_sum {M : I → ℝ → Mat k} (s : Finset I)
    (hm : ∀ i ∈ s, entrywise (M i))
    (hb : ∀ t, ∑ i ∈ s, opSize (M i t)^2 ≤ B) (u v : ℝ) :
    ∑ i ∈ s, opSize (mean (M i) u v)^2 ≤ B := by
  have hc (i : I) (hi : i ∈ s) (t : ℝ) : normCap (M i t) (Real.sqrt B) := by
    apply cap_iff_opSize.mpr
    apply Real.le_sqrt_of_sq_le
    exact (single_le_sum (f:=fun j => opSize (M j t)^2)
      (fun _ _ => sq_nonneg _) hi).trans (hb t)
  refine le_trans ?_ (avg_sq_sum (z:=fun i t => opSize (M i t)) s
    (fun i hi => opSize_integrable (hm i hi) (hc i hi))
    (fun i hi => opSize_sq_integrable (hm i hi) (hc i hi)) hb u v)
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (opSize_nonneg _) 
    (opSize_mean (hm i hi) (hc i hi) u v) 2


theorem opSize_mean_sum {M : I → ℝ → Mat k} (s : Finset I)
    (hm : ∀ i ∈ s, entrywise (M i))
    (hb : ∀ t, ∑ i ∈ s, opSize (M i t) ≤ B) (u v : ℝ) :
    ∑ i ∈ s, opSize (mean (M i) u v) ≤ B := by
  have hc (i : I) (hi : i ∈ s) (t : ℝ) : normCap (M i t) B :=
    cap_iff_opSize.mpr ((single_le_sum (f:=fun j => opSize (M j t))
      (fun _ _ => opSize_nonneg _) hi).trans (hb t))
  refine (sum_le_sum fun i hi => opSize_mean (hm i hi) (hc i hi) u v).trans ?_
  rw [← avg_sum (z:=fun i t => opSize (M i t)) s
      (fun i hi => opSize_integrable (hm i hi) (hc i hi))]
  apply le_trans (le_abs_self _)
  exact avg_bound (fun t => by
    rw [abs_of_nonneg (sum_nonneg fun i _ => opSize_nonneg _)]
    exact hb t) u v

end Monitoring.Refine
