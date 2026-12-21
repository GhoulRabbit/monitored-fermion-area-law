import Monitoring.LogLoss
import Monitoring.PowerSum

open Real MeasureTheory Finset
noncomputable section
namespace Monitoring
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b e a : ℝ} {L : ℕ}

lemma mean_log_le {F : Ω → ℝ} (pos : 0 < a) (hf : ∀ᵐ ω ∂P, 0 < F ω)
    (fin : Integrable F P) (fin' : Integrable (fun ω => log (F ω)) P)
    (h : (∫ ω, F ω ∂P) ≤ a) :
    (∫ ω, log (F ω) ∂P) ≤ log a := by
  have ic : Integrable (fun _ : Ω => log a-1) P := integrable_const _
  calc
    _ ≤ ∫ ω, F ω/a + (log a-1) ∂P := by
      apply integral_mono_ae fin' ((fin.div_const _).add ic)
      filter_upwards [hf] with ω hw
      have m := log_le_sub_one_of_pos (div_pos hw pos)
      rw [Real.log_div hw.ne' pos.ne'] at m
      change log (F ω) ≤ F ω / a + (log a-1)
      linarith
    _ = (∫ ω, F ω ∂P) / a + (log a-1) := by
      rw [integral_add (fin.div_const a) ic, integral_div]
      simp
    _ ≤ _ := by linarith [(div_le_one pos).mpr h]

theorem occupation_log (hb : 0 < b) (hb' : b ≤ 1/2)
    (he : 0 < e) (he' : e ≤ 1) {F : Ω → ℝ} (hf : ∀ᵐ ω ∂P, 0 < F ω)
    (fin : Integrable F P) (fin' : Integrable (fun ω => log (F ω)) P)
    (h : (∫ ω, F ω ∂P) ≤ (1+e)^(2*L)) :
    b/(1-b)*(∫ ω, log (F ω) ∂P) ≤ 2*L*e^b := by
  have t := mean_log_le (by positivity) hf fin fin' h
  have l : log (1+e) ≤ e := by linarith [log_le_sub_one_of_pos (show 0 < 1+e by linarith)]
  have d : 0 < 1-b := by linarith
  have g : b/(1-b) ≤ 1 := (div_le_one d).mpr (by linarith)
  have ne : 0 ≤ b/(1-b) := div_nonneg hb.le d.le
  have pow : e ≤ e^b := self_le_rpow_of_le_one he.le he' (by linarith)
  rw [log_pow, Nat.cast_mul, Nat.cast_ofNat] at t
  apply (mul_le_mul_of_nonneg_left t ne).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (l.trans pow) (by positivity : (0:ℝ) ≤ 2*L)) ne).trans
  exact mul_le_of_le_one_left (by positivity) g

theorem ratio_log (he : 0 < e) :
    4/e^b * ((L:ℝ)*e^(2*b)) = 4*L*e^b := by
  have h := rpow_pos_of_pos he b
  rw [two_mul b, rpow_add he]
  field_simp
  ring
end Monitoring
