import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Power and logarithmic estimates tangent at probability one. -/
noncomputable section
namespace Monitoring
open Real
variable {a y : ℝ}

def tangentHalf (a y : ℝ) : ℝ := Real.sqrt y + (2*a-1)*(y - Real.sqrt y)

theorem tangent_id (a : ℝ) (hy : 0 ≤ y) :
    tangentHalf a y = Real.sqrt y * (1 + (2*a-1)*(Real.sqrt y-1)) := by
  unfold tangentHalf
  nlinarith [congrArg (fun t : ℝ => (2*a-1)*t) (Real.sq_sqrt hy)]

theorem power_factor_half (hy : 0 < y) (a : ℝ) :
    y^a = Real.sqrt y * (Real.sqrt y)^(2*a-1) := by
  have hp := Real.sqrt_pos.mpr hy
  calc
    y^a = ((Real.sqrt y)^(2:ℝ))^a := by rw [rpow_two,Real.sq_sqrt hy.le]
    _ = (Real.sqrt y) ^ (2*a-1+1) := by rw [← rpow_mul hp.le,sub_add_cancel]
    _ = _ := by rw [rpow_add_one hp.ne',mul_comm]

theorem tangent_small (ha : 1/2 ≤ a) (hu : a ≤ 1) (hy : 0 ≤ y) :
    y^a ≤ tangentHalf a y := by
  rcases hy.eq_or_lt with rfl | h
  · simp [zero_rpow (show a ≠ 0 by linarith),tangentHalf]
  rw [power_factor_half h,tangent_id _ h.le]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have e := rpow_one_add_le_one_add_mul_self (show -1 ≤ Real.sqrt y - 1 by
    linarith [Real.sqrt_nonneg y]) (by linarith : 0 ≤ 2*a-1) (by linarith)
  rwa [add_sub_cancel] at e

theorem tangent_large (ha : 1 ≤ a) (hy : 0 ≤ y) : tangentHalf a y ≤ y^a := by
  rcases hy.eq_or_lt with rfl | h
  · simp [zero_rpow (show a ≠ 0 by linarith),tangentHalf]
  rw [power_factor_half h,tangent_id _ h.le]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have e := one_add_mul_self_le_rpow_one_add (show -1 ≤ Real.sqrt y - 1 by
    linarith [Real.sqrt_nonneg y]) (by linarith : 1 ≤ 2*a-1)
  rwa [add_sub_cancel] at e

theorem tangent_log (hy : 0 ≤ y) : 2*(y - Real.sqrt y) ≤ y * log y := by
  rcases hy.eq_or_lt with rfl | h
  · simp
  have hp := Real.sqrt_pos.mpr h
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,log_sqrt h.le] at he
  have g := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub,mul_one] at g
  have e : y * (Real.sqrt y)⁻¹ = Real.sqrt y := by
    rw [← div_eq_mul_inv,div_eq_iff hp.ne',← pow_two,Real.sq_sqrt h.le]
  rw [e] at g
  linarith

end Monitoring
