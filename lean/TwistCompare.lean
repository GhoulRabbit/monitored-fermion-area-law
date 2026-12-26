import TwistRank

/-! A recordwise bound via one signed matrix coefficient, with the factor
sqrt(cosh(4s)) per marked site. No invertibility condition on the filter. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix
variable {k : ℕ} {J : Type*} [Fintype J]

theorem positive_mean {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : t^2 ≤ x * y) :
    t ≤ (x+y)/2 := by
  have ha : t^2 ≤ ((x+y)/2)^2 := by nlinarith [sq_nonneg (x-y)]
  exact le_of_sq_le_sq ha (by positivity)

theorem compare_boost {q : Occ k} {U V : Matrix (Occ k) J ℂ} (hV : vacant q V)
    (hv : marked q U ≤ probabilityWeight V) (s : ℝ) {l : List (Fin k)}
    (hd : l.Nodup) (hq : q ⊆ l.toFinset) :
    marked q U * Real.sqrt (Real.cosh (4*s))^q.card ≤
    (Real.sqrt (probabilityWeight (boost s l (join U V))) +
     Real.sqrt (probabilityWeight (boost (-s) l (join U V)))) / 2 := by
  apply positive_mean (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans ?_ (pair_le q _ _)
  rw [pair_all s (join_empty U hV) hd hq, pair_join U hV]
  have hh := (Real.cosh_pos (4*s)).le
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hh,
      mul_comm (_^2),sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (marked_nn q U)) (pow_nonneg hh _)

theorem compare_schmidt [DecidableEq J] {q : Occ k} {U V : Matrix (Occ k) J ℂ}
    (hV : vacant q V) (hv : marked q U ≤ probabilityWeight V) (s : ℝ)
    {l : List (Fin k)} (hd : l.Nodup) (hq : q ⊆ l.toFinset) :
    marked q U * Real.sqrt (Real.cosh (4*s))^q.card ≤
    (schmidtSum (boost s l (join U V)) + schmidtSum (boost (-s) l (join U V))) / 2 :=
  (compare_boost hV hv s hd hq).trans
    (div_le_div_of_nonneg_right (add_le_add (sqrt_le_schmidt _) (sqrt_le_schmidt _))
      (by norm_num))

end Monitoring.Twist
