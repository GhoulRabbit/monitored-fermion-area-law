import Prices
import Mathlib.Data.Nat.Choose.Bounds

/-! Sparse bit strings give a sharper bound than the contour estimate.
The direct numerical bound is (exp 1 * Δ)^k, so in particular one
recovers the stated (4 Δ)^k. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Real

theorem ratio (k : ℕ) :
    ((k:ℝ)+1+1)^(k+1) ≤ Real.exp 1 * ((k:ℝ)+1)^(k+1) := by
  have hp : 0 < (k:ℝ) + 1 := by positivity
  have h : (k:ℝ)+1+1 ≤ Real.exp (((k:ℝ)+1)⁻¹) * ((k:ℝ)+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp.le)
    rw [add_mul,inv_mul_cancel₀ hp.ne',one_mul,add_comm]
  apply (pow_le_pow_left₀ (by positivity) h (k+1)).trans_eq
  rw [mul_pow,← Real.exp_nat_mul, Nat.cast_add,Nat.cast_one,mul_inv_cancel₀ hp.ne']

theorem factorial (k : ℕ) :
    ((k:ℝ)+1)^k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ _ := ratio k
      _ = Real.exp 1 * (((k:ℝ)+1)^k * ((k:ℝ)+1)) := by rw [pow_succ]
      _ ≤ Real.exp 1 * ((Real.exp 1 ^ k * (k.factorial:ℝ)) * ((k:ℝ)+1)) := by
        gcongr
      _ = _ := by rw [pow_succ]; ring

theorem choose_exp (k Δ : ℕ) :
    (((k+1)*Δ).choose k : ℝ) ≤ (Real.exp 1 * Δ)^k := by
  refine (Nat.choose_le_pow_div k ((k+1)*Δ)).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos : 0 < (k.factorial:ℝ))]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right (factorial k) (by positivity : 0 ≤ (Δ:ℝ)^k)).trans_eq
    (by ring)

theorem choose_three (k Δ : ℕ) : ((k+1)*Δ).choose k ≤ (3*Δ)^k := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h : (((k+1)*Δ).choose k : ℝ) ≤ (3 * (Δ:ℝ))^k := by
    apply (choose_exp k Δ).trans
    gcongr
  exact_mod_cast h

end Monitoring.Frontier