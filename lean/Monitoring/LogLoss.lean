import Monitoring.Tilt

open Finset Real
noncomputable section
namespace Monitoring

variable {ι : Type*} [Fintype ι] {b e r x : ℝ}

lemma log_concave_power (hb : 0 < b) (hb' : b ≤ 1) (hx : 0 ≤ x) :
    log (1+x) ≤ x^b / b := by
  have a := add_pos_of_pos_of_nonneg one_pos hx
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos a b)
  rw [log_rpow a] at h
  have t := rpow_add_le_add_rpow zero_le_one hx hb.le hb'
  rw [one_rpow] at t
  rw [le_div_iff₀ hb]
  linarith

lemma log_penalty (hb : 0 < b) (hb' : b ≤ 1/2) (he : 0 < e) (hr : 0 ≤ r) :
    log (1+penalty b e r) ≤ (4/e^b) * r^(2*b) := by
  have h : 0 < 1-b := by linarith
  have z := div_nonneg (sq_nonneg r) he.le
  apply (log_concave_power h (by linarith) (penalty_nonneg he r)).trans
  rw [penalty, mul_rpow (by norm_num) (rpow_nonneg z _),
    ← rpow_mul z, div_mul_cancel₀ _ h.ne', div_rpow (sq_nonneg _) he.le,
    ← Real.rpow_natCast_mul hr, Nat.cast_ofNat]
  have a : (2:ℝ)^(1-b) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show 1-b ≤ 1 by linarith)
  have bd : (2:ℝ)^(1-b)/(1-b) ≤ 4 := (div_le_iff₀ h).mpr (by linarith)
  have ep := Real.rpow_pos_of_pos he b
  have rn := rpow_nonneg hr (2*b)
  calc
    _ = ((2:ℝ)^(1-b)/(1-b)) * (r^(2*b)/e^b) := by ring
    _ ≤ 4 * (r^(2*b)/e^b) := mul_le_mul_of_nonneg_right bd (div_nonneg rn ep.le)
    _ = _ := by ring

theorem log_loss (r : ι → ℝ) (p q : Finset ι → ℝ)
    (identity : ∀ J, p J = q J * ∏ j ∈ J, (r j)^2)
    (hr : ∀ i, 0 ≤ r i) (hq : ∀ J, 0 ≤ q J) (he : 0 < e) (hb : 0 < b)
    (hb' : b ≤ 1/2) (ht : 0 < tilted q e) (hl : 0 < loss b p) :
    log (loss b p)/(1-b) ≤
      b/(1-b)*log (tilted q e) + (4/e^b)*(∑ j, r j^(2*b)) := by
  let w := fun j => 1 + penalty b e (r j)
  have wp (j : ι) : 0 < w j :=
    add_pos_of_pos_of_nonneg one_pos (penalty_nonneg he _)
  have pp : 0 < ∏ j, w j := prod_pos fun j _ => wp j
  have h : b < 1 := by linarith
  have hh := log_le_log hl (tilt_all r p q identity hq he hb h ht)
  have eq : log ((tilted q e)^b * (∏ j, w j)^(1-b)) =
      b*log (tilted q e) + (1-b)*(∑ j, log (w j)) := by
    rw [log_mul (rpow_pos_of_pos ht _).ne' (rpow_pos_of_pos pp _).ne',
      log_rpow ht, log_rpow pp, log_prod _ _ (fun j _ => (wp j).ne')]
  have hp : 0 < 1-b := sub_pos.mpr h
  apply (div_le_div_of_nonneg_right (hh.trans_eq eq) hp.le).trans
  rw [add_div, mul_div_cancel_left₀ _ hp.ne', div_mul_eq_mul_div b, mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun j _ => log_penalty hb hb' he (hr j))
end Monitoring
