import Monitoring.Row
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace Monitoring
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {ξ P : Measure Ω}
variable {J C : Type*} [Fintype J]

/-- A single linearization at fixed density p. The record-wise bound
    is uniform in the dual direction, including directions chosen from x. -/
theorem integral_row {x : Ω → J → ℝ} {p : Ω → ℝ} {s : Finset C}
    {f : C → Ω → J → ℝ} {b : C → Ω → ℝ} {B : C → ℝ}
    (decomp : ∀ᵐ ω ∂ξ, ∀ j, p ω * x ω j = ∑ c ∈ s, f c ω j)
    (hb : ∀ᵐ ω ∂ξ, ∀ c ∈ s, 0 ≤ b c ω)
    (pay : ∀ᵐ ω ∂ξ, ∀ c ∈ s, ∀ y : J → ℝ,
       (∑ j, y j * f c ω j) ≤ radius y * b c ω)
    (hbInt : ∀ c ∈ s, Integrable (b c) ξ)
    (cost : ∀ c ∈ s, (∫ ω, b c ω ∂ξ) ≤ B c)
    (hxInt : Integrable (fun ω => p ω * radius (x ω)) ξ)
    (born : (∫ ω, radius (x ω) ∂P) = ∫ ω, p ω * radius (x ω) ∂ξ) :
    (∫ ω, radius (x ω) ∂P) ≤ ∑ c ∈ s, B c := by
  rw [born]
  calc
    _ ≤ ∫ ω, ∑ c ∈ s, b c ω ∂ξ := by
      apply integral_mono_ae hxInt (integrable_finset_sum s hbInt)
      filter_upwards [decomp, hb, pay] with ω h₁ h₂ h₃
      exact component_row s h₁ h₂ h₃
    _ = ∑ c ∈ s, ∫ ω, b c ω ∂ξ := integral_finset_sum s hbInt
    _ ≤ _ := sum_le_sum cost

theorem average_power [IsProbabilityMeasure P] {F : Ω → ℝ} {δ K : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hf : ∀ᵐ ω ∂P, 0 ≤ F ω)
    (hint : Integrable F P) (hp : Integrable (fun ω => F ω ^ δ) P)
    (h : (∫ ω, F ω ∂P) ≤ K) :
    (∫ ω, F ω ^ δ ∂P) ≤ K ^ δ := by
  calc
    _ ≤ (∫ ω, F ω ∂P) ^ δ :=
      (Real.concaveOn_rpow hδ hδ').le_map_integral
        (Real.continuous_rpow_const hδ).continuousOn isClosed_Ici hf hint hp
    _ ≤ _ := Real.rpow_le_rpow (integral_nonneg_of_ae hf) h hδ

end Monitoring
