import Monitoring.Deterministic
import Monitoring.ComponentCost
import Mathlib.Algebra.Order.Floor.Ring

open Real Filter Topology
noncomputable section
namespace Monitoring

variable {τ t u v a : ℝ}

theorem discounts (hu : 1 < u) (hv : 0 < v) (ht : 0 < τ) :
    Discounts u⁻¹ (exp (-v*τ)) ∧ u⁻¹ < 1 ∧ exp (-v*τ) < 1 := by
  have hz : 0 < u := lt_trans one_pos hu
  have ze : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
  have he : exp (-v*τ) < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hv) ht)
  exact ⟨⟨(inv_pos.mpr hz).le, ze.le, (exp_pos _).le, he.le⟩, ze, he⟩

theorem initial_layer (hv : 0 < v) (ht : 0 < τ)
    (b : exp (v*τ) ≤ 21/20) (t : ℝ) :
    exp (-v*τ) ^ ⌊t/τ⌋₊ ≤ (21/20)*exp (-v*t) := by
  have bound := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (t/τ))
  calc
    _ = exp (↑⌊t/τ⌋₊ * (-v*τ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ exp (v*τ - v*t) := by
      apply exp_le_exp.mpr
      nlinarith [mul_lt_mul_of_pos_left bound hv]
    _ = exp (v*τ) * exp (-v*t) := by rw [← exp_add, neg_mul, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right b (exp_pos _).le

theorem layer_cap {m : ℕ} (hv : 0 < v) (ht : 0 < τ)
    (b : exp (v*τ) ≤ 21/20) (hm : ⌊t/τ⌋₊ ≤ m) :
    exp (-v*τ) ^ m ≤ (21/20)*exp (-v*t) :=
  (pow_le_pow_of_le_one (exp_pos _).le
    (discounts (u := 2) (by norm_num) hv ht).2.2.le hm).trans (initial_layer hv ht b _)

theorem white_layer (ha : 0 < a) :
    let v := (a/2)*log (21/20)
    0 < v ∧ 0 < 2/a ∧ exp (v*(2/a)) = 21/20 := by
  have pos : 0 < log (21/20) := log_pos (by norm_num)
  refine ⟨by positivity, by positivity, ?_⟩
  rw [show a/2 * log (21/20)*(2/a) = log (21/20) by field_simp, exp_log (by norm_num)]

/-- Total charge from taking a distinguished crossing edge in each
    possible layer, counted backwards from the measurement time. -/
theorem layer_sum {q x : ℝ} (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hx' : x < 1)
    (M : ℕ) :
    ∑ k ∈ Finset.range M, (2/q * (x/(1-x))) * q^(k+1) ≤
      2 * x / ((1-x)*(1-q)) := by
  have cc : 0 ≤ 2 / q * (x / (1-x)) := by
    have := sub_pos.mpr hx'
    positivity
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric_cap M hq.le hq') cc).trans_eq
  have := sub_pos.mpr hx'
  have := sub_pos.mpr hq'
  field_simp
  ring
end Monitoring
