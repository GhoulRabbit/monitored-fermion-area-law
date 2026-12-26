import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace Monitoring

variable {J : Type*} [Fintype J]

/-- Euclidean norm of a real Majorana row. Off the diagonal the
    correlations are purely imaginary, and we take their imaginary parts. -/
def radius (x : J → ℝ) := Real.sqrt (∑ j, x j ^ 2)

theorem radius_nonneg (x : J → ℝ) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem radius_sq (x : J → ℝ) : radius x ^ 2 = ∑ j, x j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The dual direction may be chosen separately at every record. -/
theorem row_bound {x : J → ℝ} {b p : ℝ} (hb : 0 ≤ b)
    (test : ∀ y : J → ℝ, p * (∑ j, y j * x j) ≤ radius y * b) :
    p * radius x ≤ b := by
  by_cases h : radius x = 0
  · simpa [h]
  have hp : 0 < radius x := lt_of_le_of_ne (radius_nonneg x) (Ne.symm h)
  refine le_of_mul_le_mul_left ?_ hp
  calc
    radius x * (p * radius x) = p * radius x ^ 2 := by ring
    _ = p * (∑ j, x j * x j) := by rw [radius_sq]; simp_rw [sq]
    _ ≤ radius x * b := test x

/-- Group the *unnormalized* row by its connected component before
    bounding the record integrals. The majorants do not depend on y. -/
theorem component_row {C : Type*} (s : Finset C)
    {x : J → ℝ} {p : ℝ} {f : C → J → ℝ} {b : C → ℝ}
    (decomp : ∀ j, p * x j = ∑ c ∈ s, f c j)
    (hb : ∀ c ∈ s, 0 ≤ b c)
    (pay : ∀ c ∈ s, ∀ y : J → ℝ, (∑ j, y j * f c j) ≤ radius y * b c) :
    p * radius x ≤ ∑ c ∈ s, b c := by
  refine row_bound (sum_nonneg hb) ?_
  intro y
  calc
    p * (∑ j, y j * x j) = ∑ j, y j * (p * x j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ c ∈ s, y j * f c j := by simp_rw [decomp, mul_sum]
    _ = ∑ c ∈ s, ∑ j, y j * f c j := sum_comm
    _ ≤ ∑ c ∈ s, radius y * b c := sum_le_sum (fun c h => pay c h y)
    _ = _ := (mul_sum _ _ _).symm

end Monitoring
