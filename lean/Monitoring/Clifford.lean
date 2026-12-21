import Monitoring.Row
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Module.BigOperators

noncomputable section
namespace Monitoring
open Finset
variable {R J : Type*} [Fintype J] [DecidableEq J]
variable [NormedRing R] [NormedAlgebra ℝ R] [StarRing R]

/-- The real Clifford relations for the external Majoranas. -/
structure Clifford (W : J → R) : Prop where
  herm : ∀ i, star (W i) = W i
  anti : ∀ i j, W i * W j + W j * W i = if j = i then 1 + 1 else 0

variable {W : J → R}

theorem Clifford.square (h : Clifford W) (y : J → ℝ) :
    (∑ i, y i • W i) * (∑ i, y i • W i) = (∑ i, y i ^ 2) • (1 : R) := by
  let X := ∑ j, y j • W j
  have step (i : J) : W i * X + X * W i = y i • (1 + 1 : R) := by
    unfold X
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h.anti]
    simp
  apply smul_right_injective R (show (2 : ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [two_smul ℝ, two_smul ℝ, ← smul_add]
  change (∑ i, y i • W i) * X + X * (∑ i, y i • W i) = _
  conv_lhs => lhs; rw [Finset.sum_mul]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.sum_smul]
  refine sum_congr rfl ?_
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, step, smul_smul, sq]

variable [StarModule ℝ R] [CStarRing R] [NormOneClass R]

/-- No dimension factor appears when one tests a whole covariance row. -/
theorem Clifford.norm (h : Clifford W) (y : J → ℝ) :
    ‖∑ i, y i • W i‖ = radius y := by
  have s : star (∑ i, y i • W i) = ∑ i, y i • W i := by
    simp only [star_sum, star_smul, star_trivial, h.herm]
  have e : ‖∑ i, y i • W i‖ ^ 2 = radius y ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, s, h.square, norm_smul, norm_one,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg _),
      radius_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (radius_nonneg y)).mp e

/-- A trace pairing composed with the Majorana at the starting site is
    one real linear functional on the external Majorana algebra. -/
theorem Clifford.test (h : Clifford W) {b : ℝ} (φ : R →ₗ[ℝ] ℝ)
    (bound : ∀ A, φ A ≤ ‖A‖ * b) (y : J → ℝ) :
    (∑ j, y j * φ (W j)) ≤ radius y * b := by
  have t := bound (∑ i, y i • W i)
  simpa only [h.norm, map_sum, map_smul, smul_eq_mul] using t

end Monitoring
