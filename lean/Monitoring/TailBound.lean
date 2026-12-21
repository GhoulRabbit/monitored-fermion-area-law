import Monitoring.ExteriorMean
import Monitoring.LogMean

open Real MeasureTheory Finset
noncomputable section
namespace Monitoring

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {b e : ℝ} {L : ℕ}

/-- Inputs from a measured singular occupation basis. The two mean
    inequalities are obtained from the one-leg and exterior estimates.
    The last inequality uses the Schmidt decomposition across the cut. -/
structure Occupations (ι : Type*) [Fintype ι] (P : Measure Ω)
    (b e : ℝ) (S G : Ω → ℝ) where
  r : Ω → ι → ℝ
  p : Ω → Finset ι → ℝ
  q : Ω → Finset ι → ℝ
  identity : ∀ᵐ ω ∂P, ∀ J, p ω J = q ω J * ∏ j ∈ J, (r ω j)^2
  ratios : ∀ᵐ ω ∂P, ∀ i, 0 ≤ r ω i
  majorant : ∀ᵐ ω ∂P, ∀ J, 0 ≤ q ω J
  positive : ∀ᵐ ω ∂P, 0 < tilted (q ω) e
  nonzero : ∀ᵐ ω ∂P, 0 < loss b (p ω)
  fin : Integrable (fun ω => tilted (q ω) e) P
  logarithm : Integrable (fun ω => log (tilted (q ω) e)) P
  linear : Integrable (fun ω => ∑ i, r ω i) P
  powers : Integrable (fun ω => ∑ i, (r ω i)^(2*b)) P
  first : (∫ ω, ∑ i, r ω i ∂P) ≤ (Fintype.card ι:ℝ) * e
  moment : (∫ ω, tilted (q ω) e ∂P) ≤ (1+e)^(2*Fintype.card ι)
  schmidt : ∀ᵐ ω ∂P, S ω ≤ G ω + log (loss b (p ω)) / (1-b)

theorem tail_bound (hb : 0 < b) (hb' : b ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1)
    {S G : Ω → ℝ} (finS : Integrable S P) (finG : Integrable G P)
    (data : Occupations ι P b e S G) :
    (∫ ω, S ω ∂P) ≤ (∫ ω, G ω ∂P) + 6 * Fintype.card ι * e^b := by
  let a := b / (1-b)
  let d := 4 / e^b
  let g := fun ω => log (tilted (data.q ω) e)
  let h := fun ω => ∑ i, data.r ω i ^ (2*b)
  have ig : Integrable (fun ω => a*g ω) P := data.logarithm.const_mul _
  have ih : Integrable (fun ω => d*h ω) P := data.powers.const_mul _
  have first : a*(∫ ω, g ω ∂P) ≤ 2*Fintype.card ι*e^b :=
    occupation_log hb hb' he he' data.positive data.fin data.logarithm data.moment
  have powers : (∫ ω, h ω ∂P) ≤ Fintype.card ι * e^(2*b) :=
    expected_power_sum (by linarith) (by linarith) he le_rfl data.r data.ratios
      data.linear data.powers data.first
  have second : d*(∫ ω, h ω ∂P) ≤ 4*Fintype.card ι*e^b :=
    (mul_le_mul_of_nonneg_left powers (show 0 ≤ d by unfold d; positivity)).trans_eq
      (ratio_log he)
  calc
    _ ≤ ∫ ω, G ω + (a*g ω + d*h ω) ∂P := by
      apply integral_mono_ae finS (finG.add (ig.add ih))
      filter_upwards [data.identity, data.ratios, data.majorant,
        data.positive, data.nonzero, data.schmidt] with ω id r q t u w
      exact w.trans (add_le_add le_rfl (log_loss _ _ _ id r q he hb hb' t u))
    _ = (∫ ω, G ω ∂P) + (a*(∫ ω, g ω ∂P) + d*(∫ ω, h ω ∂P)) := by
      have both : Integrable (fun ω => a*g ω + d*h ω) P := ig.add ih
      rw [integral_add finG both, integral_add ig ih, integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith
end Monitoring
