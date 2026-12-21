import Monitoring.Row
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Monitoring

/-- Singular occupation data, in the right singular basis of K.
    f J includes the squared top singular value and the input weight.
    No division by a singular value occurs, even at exact projections. -/
structure Modes (ι : Type*) where
  r : ι → ℝ
  f : Finset ι → ℝ
  r0 : ∀ i, 0 ≤ r i
  r1 : ∀ i, r i ≤ 1
  f0 : ∀ J, 0 ≤ f J

namespace Modes
variable {ι : Type*} [DecidableEq ι] (S : Modes ι)

def mass (J : Finset ι) := S.f J * ∏ j ∈ J, (S.r j)^2
def toggle (i : ι) (J : Finset ι) :=
  S.f J * S.r i * ∏ j ∈ J.erase i, (S.r j)^2

omit [DecidableEq ι] in
lemma nonneg (J : Finset ι) : 0 ≤ S.mass J :=
  mul_nonneg (S.f0 _) (prod_nonneg (fun _ _ => sq_nonneg _))

lemma toggle_nonneg (i : ι) (J : Finset ι) : 0 ≤ S.toggle i J :=
  mul_nonneg (mul_nonneg (S.f0 _) (S.r0 _)) (prod_nonneg fun _ _ => sq_nonneg _)

theorem occupied (i : ι) (J : Finset ι) (h : i ∈ J) :
    S.mass J ≤ S.toggle i J := by
  unfold mass toggle
  rw [← mul_prod_erase J _ h, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le (S.r0 i) (S.r1 i)) (S.f0 J))
    (prod_nonneg fun _ _ => sq_nonneg _)

theorem ratio (i : ι) (J : Finset ι) : S.mass J * S.r i ≤ S.toggle i J := by
  by_cases h : i ∈ J
  · exact (mul_le_of_le_one_right (S.nonneg J) (S.r1 i)).trans (S.occupied i J h)
  · unfold mass toggle
    rw [erase_eq_of_not_mem h, mul_right_comm]

variable [Fintype ι]
def density := ∑ J : Finset ι, S.mass J
def count := ∑ J : Finset ι, (J.card : ℝ) * S.mass J
def flipSum := ∑ i, ∑ J : Finset ι, S.toggle i J

theorem ratio_bound : S.density * (∑ i, S.r i) ≤ S.flipSum := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [density, sum_mul]
  exact sum_le_sum fun J _ => S.ratio i J

theorem count_bound : S.count ≤ S.flipSum := by
  unfold count flipSum
  rw [sum_comm (f := fun i J => S.toggle i J)]
  apply sum_le_sum
  intro J _
  calc
    _ = ∑ _i ∈ J, S.mass J := by simp
    _ ≤ ∑ i ∈ J, S.toggle i J := sum_le_sum fun i hi => S.occupied i J hi
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => S.toggle_nonneg i J)
end Modes
end Monitoring
