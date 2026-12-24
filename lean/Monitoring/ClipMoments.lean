import Monitoring.ClipLower

/-! Integrability and measurability of powers of the occupation ratios. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame MeasureTheory
variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {b : ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → Data k}

def ratios (z : Data k) (j : Fin k) : ℝ := (z.2.2 j).val

theorem ratio_measurable (ht : Measurable t) (j : Fin k) :
    Measurable (fun ω => ratios (t ω) j) := by
  exact (continuous_subtype_val.comp (continuous_apply j)).measurable.comp ht.snd.snd

theorem ratios_integrable (ht : Measurable t) (hb : 0 ≤ b) :
    Integrable (fun ω => ∑ i, ratios (t ω) i ^ b) P := by
  refine integrable_finset_sum _ ?_
  intro i _
  have h : Measurable (fun ω => ratios (t ω) i ^ b) :=
    (ratio_measurable ht i).pow_const b
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ω
  rw [ratios,Real.norm_of_nonneg (Real.rpow_nonneg ((t ω).2.2 i).property.1 b)]
  exact Real.rpow_le_one ((t ω).2.2 i).property.1 ((t ω).2.2 i).property.2 hb

theorem ratios_linear (ht : Measurable t) :
    Integrable (fun ω => ∑ i, ratios (t ω) i) P := by
  simpa only [Real.rpow_one] using
    (ratios_integrable (P := P) ht (zero_le_one : (0:ℝ) ≤ 1))

end Monitoring.Clip
