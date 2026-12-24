import Monitoring.ClipRatio
import Monitoring.TailBound

/-! A lower bound for the tilted mass on positive-weight records gives
integrability of its logarithm even when individual ratios vanish. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame MeasureTheory
variable {k m n : ℕ} {E Ω : Type*} [Fintype E] [MeasurableSpace Ω] {e s : ℝ}

def broad (t : Data k) (s : ℝ) (Y : Matrix (Occ k) E ℂ) (K : Mat k) :=
  unweighted t.2.1 Y s (probabilityWeight (K * Y))

theorem broad_nn (t : Data k) (s : ℝ) (Y : Matrix (Occ k) E ℂ) (K : Mat k) (I : Occ k) :
    0 ≤ broad t s Y K I :=
  div_nonneg (mul_nonneg (sq_nonneg s) (weight_nn _)) (Monitoring.weight_nn _)

theorem tilt_lower (he : 0 < e) (hu : e ≤ 1) {K : Mat k} {t : Data k}
    (eq : K = (s:ℂ) • normal chainMajorana t)
    {Y : Matrix (Occ k) E ℂ} (hp : 0 < probabilityWeight (K * Y)) :
    e^k ≤ tilted (broad t s Y K) e := by
  have h : (∑ I, probabilities t.1 (normalize (K * Y)) I) = 1 :=
    (probabilities_sum _ _).trans (normalize_one hp)
  calc
    e^k = (∑ I, probabilities t.1 (normalize (K * Y)) I) * e^k := by rw [h,one_mul]
    _ ≤ _ := by
      rw [sum_mul,tilted]
      apply sum_le_sum
      intro I _
      have card : I.card ≤ k := by simpa using card_le_univ I
      have p : (∏ i ∈ I, (t.2.2 i).val^2) ≤ 1 := by
        refine prod_le_one (fun i _ => sq_nonneg _) (fun i _ => ?_)
        exact pow_le_one₀ (t.2.2 i).property.1 (t.2.2 i).property.2
      rw [occupation_rule eq]
      exact mul_le_mul (mul_le_of_le_one_right (broad_nn t s Y K I) p)
        (pow_le_pow_of_le_one he.le hu card) (pow_nonneg he.le _) (broad_nn t s Y K I)

theorem lower_log {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᵐ ω ∂P, c ≤ F ω) (hf : Integrable F P) :
    Integrable (fun ω => Real.log (F ω)) P := by
  apply (hf.add (integrable_const |Real.log c|)).mono'
    hf.aemeasurable.log.aestronglyMeasurable
  filter_upwards [hl] with ω h
  have hp := hc.trans_le h
  have ll := Real.log_le_log hc h
  have lu := Real.log_le_sub_one_of_pos hp
  rw [Real.norm_eq_abs]
  change |Real.log (F ω)| ≤ F ω + |Real.log c|
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log c)], by linarith [abs_nonneg (Real.log c)]⟩

theorem tilt_integrable {P : Measure Ω} (q : Ω → Occ k → ℝ)
    (h : ∀ I, Integrable (fun ω => q ω I) P) (e : ℝ) :
    Integrable (fun ω => tilted (q ω) e) P :=
  integrable_finset_sum _ (fun I _ => (h I).mul_const (e^I.card))

end Monitoring.Clip
