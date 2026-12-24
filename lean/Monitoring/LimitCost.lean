import Monitoring.RawArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! A supporting scalar may be chosen separately at each record and
need not be measurable. The dominating costs are integrated on the
reference space before passing to the limit. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}

theorem pass_cost {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hm : Measurable g) (hg : ∀ ω, 0 ≤ g ω)
    (hi : ∀ i, Integrable (f i) ξ) (hf : ∀ i ω, 0 ≤ f i ω)
    (hu : ∀ i, (∫ ω, f i ω ∂ξ) ≤ B)
    (support : ∀ᵐ ω ∂ξ, ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 (g ω)) ∧
      ∀ᶠ i in atTop, y i ≤ f i ω) :
    Integrable g ξ ∧ (∫ ω, g ω ∂ξ) ≤ B := by
  let F := fun i ω => ENNReal.ofReal (f i ω)
  have hlim : (∫⁻ ω, ENNReal.ofReal (g ω) ∂ξ) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ ω, liminf (fun i => F i ω) atTop ∂ξ := by
        apply lintegral_mono_ae
        filter_upwards [support] with ω hw
        obtain ⟨y,hy,he⟩ := hw
        have h' : Tendsto (fun i => ENNReal.ofReal (y i)) atTop
            (𝓝 (ENNReal.ofReal (g ω))) := (ENNReal.continuous_ofReal.tendsto _).comp hy
        rw [← h'.liminf_eq]
        exact liminf_le_liminf (he.mono fun i h => ENNReal.ofReal_le_ofReal h)
      _ ≤ liminf (fun i => ∫⁻ ω, F i ω ∂ξ) atTop :=
        lintegral_liminf_le' (fun i => (hi i).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal B := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        refine Eventually.of_forall (fun i => ?_)
        unfold F
        rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hf i))]
        exact ENNReal.ofReal_le_ofReal (hu i)
  have hn : 0 ≤ᵐ[ξ] g := Eventually.of_forall hg
  have hh : Integrable g ξ := ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hh,(ENNReal.ofReal_le_ofReal_iff hb).mp <|
    (ofReal_integral_eq_lintegral_ofReal hh hn).le.trans hlim⟩

end Monitoring.Approximation
