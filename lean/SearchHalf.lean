import SearchNumerics

/-! Explicit numerical parameters for the weighted exploration.
The estimates are rational, with the exponential at one controlled by
the numerical bounds in Mathlib. -/
noncomputable section
namespace Monitoring.Frontier
open Real

theorem half_up : Real.exp (1/2) < 33/20 := by
  rw [Real.exp_half]
  exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])

theorem half_down : Real.exp (-(1/2)) < 607/1000 := by
  rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _),Real.exp_half]
  have h : (1000:ℝ)/607 < √(Real.exp 1) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    linarith [Real.exp_one_gt_d9]
  linarith

theorem three_tenths : Real.exp (3/10) < 27/20 := by
  have h : Real.exp (3/10) ^ 10 < (27/20:ℝ) ^ 10 := by
    rw [← Real.exp_nat_mul, show (10:ℕ) * (3/10:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
    refine (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num : 3 ≠ 0)).trans ?_
    norm_num
  exact lt_of_not_ge (fun he => (not_le.mpr h) (pow_le_pow_left₀ (by norm_num) he _))

theorem small_exp : Real.exp (37/125) < 269/200 := by
  have h : Real.exp (37/125) * (1/250 + 1) ≤ Real.exp (3/10) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    norm_num
  linarith [three_tenths]

theorem small_step {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (h : (n:ℝ)*y*(269/200) ≤ 37/125) :
    (1 + y * (269/200)) ^ n ≤ (269/200:ℝ) := by
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n).trans ?_
  rw [← Real.exp_nat_mul, ← mul_assoc]
  exact (Real.exp_le_exp.mpr h).trans small_exp.le

theorem new_discount {a : ℝ} (ha : 0 < a) :
    (21/20) * (Real.exp (-a * (1/(2*a))) + (269/200-1)) < 1 := by
  have he : -a * (1/(2*a)) = -(1/2) := by field_simp; ring
  rw [he]
  linarith [half_down]

theorem half_price {R h ν a : ℝ} (ha : 0 < a) (hr : 1 < R)
    (h₁ : 2*R*h + 2*R^2*ν ≤ a) :
    Monitoring.price R h ν (1/(2*a)) < (33/20)/(R-1) := by
  have he : (2*R*h + 2*R^2*ν) * (1/(2*a)) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*a)]
    linarith
  exact div_lt_div_of_pos_right ((Real.exp_le_exp.mpr he).trans_lt half_up) (by linarith)

end Monitoring.Frontier