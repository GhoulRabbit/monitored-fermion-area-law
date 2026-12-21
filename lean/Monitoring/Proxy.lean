import Monitoring.Area
import Monitoring.PowerSum

open Finset Real MeasureTheory
noncomputable section
namespace Monitoring

variable {ι : Type*} [Fintype ι] {b e : ℝ} {A : Finset ℕ} {L : ℕ}

/-- A bound on the squared Frobenius deviation from a pure covariance,
    written using the Frobenius inner product in the singular basis. -/
theorem frobenius_error (x y : ι → ℝ) (N l : ℝ)
    (pure : ∑ i, (y i)^2 = 2*l) (contract : ∑ i, (x i)^2 ≤ 2*l)
    (overlap : ∑ i, x i * y i = 2*l - 4*N) :
    ∑ i, (x i-y i)^2 ≤ 8*N := by
  simp_rw [sub_sq, mul_assoc (2:ℝ)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, overlap, pure]
  linarith

theorem row_difference (x y : ι → ℝ) :
    radius y ≤ radius x + radius (fun j => y j - x j) := by
  let z := fun j => y j - x j
  apply le_of_sq_le_sq _ (add_nonneg (radius_nonneg _) (radius_nonneg _))
  have eq : radius y ^ 2 = radius x ^ 2 + 2*(∑ i, x i*z i) + radius z ^2 := by
    rw [radius_sq, radius_sq, radius_sq, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [z]
    ring
  have h : (∑ j, x j*z j) ≤ radius x * radius z :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  change radius y ^ 2 ≤ (radius x+radius z)^2
  linarith

theorem row_power_error (hb : 0 < b) (hb' : b ≤ 1/2) (x y : ι → ℝ) :
    radius y ^ exponent b ≤ radius x ^ exponent b +
      ((∑ j, (y j - x j)^2) : ℝ) ^ b := by
  have h : exponent b = 2*b := min_eq_right (by linarith)
  have n := radius_nonneg (fun j => y j - x j)
  apply (Real.rpow_le_rpow (radius_nonneg _) (row_difference x y)
    (exponent_mem hb).1.le).trans
  apply (Real.rpow_add_le_add_rpow (radius_nonneg x) n
    (exponent_mem hb).1.le (exponent_mem hb).2).trans_eq
  rw [h, ← radius_sq (fun j => y j - x j), ← Real.rpow_natCast_mul n, Nat.cast_ofNat]

theorem coeff_error (hb' : b ≤ 1/2) (he : 0 < e) :
    coefficient b / 2 * (2*(L:ℝ)*(4*e)^b) = prefactor b * L * e^b := by
  have pos := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (2*b)
  have h : exponent b = 2*b := min_eq_right (by linarith)
  rw [coefficient, h, mul_rpow (by norm_num : (0:ℝ) ≤ 4) he.le,
    show (4:ℝ) = 2^2 by norm_num, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), Nat.cast_ofNat]
  field_simp
  ring

theorem row_count_le (size : A.card ≤ L) :
    (Fintype.card (Rows A) : ℝ) ≤ 2*(L:ℝ) := by
  simp only [Rows, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by norm_num)
end Monitoring
