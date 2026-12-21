import Monitoring.Generating
import Monitoring.LogMean

open Real MeasureTheory Finset
noncomputable section
namespace Monitoring

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {r z : ℝ} {p : Finset ι → ℝ} {L : ℕ}

def excitations (p : Finset ι → ℝ) :=
  ∑ B : Finset ι, p B * (B.card : ℝ)

theorem weight_positive (hz : 0 < z) (hp : ∀ B, 0 ≤ p B)
    (unit : ∑ B, p B = 1) : 0 < tilted p z := by
  have pos : ∃ B, 0 < p B := by
    by_contra! e
    have t : ∑ B, p B ≤ 0 := sum_nonpos fun i _ => e i
    linarith
  obtain ⟨B,t⟩ := pos
  exact sum_pos' (fun i _ => mul_nonneg (hp i) (pow_nonneg hz.le i.card))
    ⟨B, mem_univ _, mul_pos t (pow_pos hz _)⟩

theorem excitation_jensen (hz : 0 < z) (hp : ∀ B, 0 ≤ p B)
    (unit : ∑ B, p B = 1) :
    excitations p * log z ≤ log (tilted p z) := by
  have ht := weight_positive hz hp unit
  have one (B : Finset ι) :
      p B * (B.card:ℝ)*log z ≤ p B * (z^B.card / tilted p z - 1 + log (tilted p z)) := by
    have b := log_le_sub_one_of_pos (div_pos (pow_pos hz B.card) ht)
    rw [log_div (by positivity) ht.ne', log_pow] at b
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (hp _)
  unfold excitations
  rw [sum_mul]
  apply (sum_le_sum fun B _ => one B).trans_eq
  simp_rw [mul_add, mul_sub, mul_one, ← mul_div_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, unit]
  change tilted p z / tilted p z - 1 + 1 * log (tilted p z) = _
  rw [div_self ht.ne', sub_self, zero_add, one_mul]

lemma log_two_thirds : (2:ℝ)/3 ≤ log 2 := by
  have b : exp (1+1) ≤ exp (↑(3:ℕ) * log 2) := by
    rw [exp_add, exp_nat_mul, exp_log (by norm_num)]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have t := exp_le_exp.mp b
  push_cast at t
  linarith

theorem excitation_mean (hr : 0 < r) (hr' : r ≤ 1)
    (p : Ω → Finset ι → ℝ) (hp : ∀ᵐ ω ∂P, ∀ B, 0 ≤ p ω B)
    (unit : ∀ᵐ ω ∂P, ∑ B, p ω B = 1)
    (fin : Integrable (fun ω => tilted (p ω) (1+r⁻¹)) P)
    (fin' : Integrable (fun ω => log (tilted (p ω) (1+r⁻¹))) P)
    (fN : Integrable (fun ω => excitations (p ω)) P)
    (moment : (∫ ω, tilted (p ω) (1+r⁻¹) ∂P) ≤ exp (6*L*r)) :
    (∫ ω, excitations (p ω) ∂P) ≤ 9*L*r := by
  have hz : 0 < 1+r⁻¹ := by positivity
  have h2 : (2:ℝ) ≤ 1+r⁻¹ := by linarith [(one_le_inv₀ hr).mpr hr']
  have lg := log_two_thirds.trans (log_le_log (by norm_num) h2)
  have pos : ∀ᵐ ω ∂P, 0 < tilted (p ω) (1+r⁻¹) := by
    filter_upwards [hp,unit] with ω hw u
    exact weight_positive hz hw u
  have h := mean_log_le (exp_pos _) pos fin fin' moment
  rw [log_exp] at h
  have e : (∫ ω, excitations (p ω) * (2/3) ∂P) ≤ 6*L*r := by
    apply le_trans _ h
    apply integral_mono_ae (fN.mul_const _) fin'
    filter_upwards [hp,unit] with ω hw u
    have n : 0 ≤ excitations (p ω) := sum_nonneg (fun i _ => mul_nonneg (hw i) (by positivity))
    exact (mul_le_mul_of_nonneg_left lg n).trans (excitation_jensen hz hw u)
  rw [integral_mul_const] at e
  linarith

end Monitoring
