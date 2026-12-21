import Monitoring.Shell
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset Real
noncomputable section
namespace Monitoring

variable {ι : Type*} [Fintype ι] {b e : ℝ}

/-- Finite Hölder in the form used after tilting the occupation weights. -/
theorem interpolate_sum (a d : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i)
    (pa : 0 < ∑ i, a i) (pd : 0 < ∑ i, d i)
    (hb : 0 < b) (hb' : b < 1) :
    (∑ i, (a i)^b * (d i)^(1-b)) ≤ (∑ i, a i)^b * (∑ i, d i)^(1-b) := by
  have bound (i : ι) :
      (a i)^b * (d i)^(1-b) / ((∑ j, a j)^b * (∑ j, d j)^(1-b)) ≤
        b * (a i / (∑ j, a j)) + (1-b) * (d i / (∑ j, d j)) := by
    rw [mul_div_mul_comm, ← Real.div_rpow (ha i) pa.le, ← Real.div_rpow (hd i) pd.le]
    exact Real.geom_mean_le_arith_mean2_weighted hb.le (sub_pos.mpr hb').le
      (div_nonneg (ha i) pa.le) (div_nonneg (hd i) pd.le) (by ring)
  apply (div_le_one (by positivity)).mp
  rw [sum_div]
  apply (sum_le_sum (fun i _ => bound i)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div, div_self pa.ne',
    div_self pd.ne']
  linarith

/-- The combinatorial identity uses all subsets, including the vacuum.
    The right side pays the cost of at most two Schmidt terms per flip. -/
def tilted (q : Finset ι → ℝ) (e : ℝ) :=
  ∑ J : Finset ι, q J * e ^ J.card

def penalty (b e r : ℝ) := 2 * (r^2/e)^(b/(1-b))
def loss (b : ℝ) (p : Finset ι → ℝ) :=
  ∑ J : Finset ι, ((2:ℝ) ^ J.card) ^ (1-b) * (p J)^b

theorem sum_penalty (r : ι → ℝ) :
    (∑ J : Finset ι, ∏ j ∈ J, penalty b e (r j)) =
      ∏ j, (1+penalty b e (r j)) := by
  rw [prod_one_add]
  simp

omit [Fintype ι] in
theorem tilt_one (r : ι → ℝ) (J : Finset ι) (q : ℝ)
    (hq : 0 ≤ q) (he : 0 < e) (hb : b < 1) :
    ((2:ℝ)^J.card) ^ (1-b) * (q * ∏ j ∈ J, (r j)^2)^b =
      (q*e^J.card)^b * (∏ j ∈ J, penalty b e (r j))^(1-b) := by
  have pos (i : ι) : 0 ≤ (r i)^2 / e := div_nonneg (sq_nonneg _) he.le
  have rest : 0 ≤ ∏ i ∈ J, (r i ^ 2 / e) := prod_nonneg fun j _ => pos j
  unfold penalty
  rw [prod_mul_distrib, prod_const,
    Real.finset_prod_rpow J (fun i => (r i)^2 / e) (fun i _ => pos i),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg rest _),
    ← Real.rpow_mul rest, div_mul_cancel₀ _ (sub_pos.mpr hb).ne']
  rw [mul_left_comm ((q*e^J.card)^b), ← Real.mul_rpow (by positivity) rest,
    prod_div_distrib, prod_const, mul_assoc q, mul_div_cancel₀ _ (by positivity)]

theorem penalty_nonneg (he : 0 < e) (u : ℝ) : 0 ≤ penalty b e u :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg (sq_nonneg _) he.le) _)

theorem tilt_all (r : ι → ℝ) (p q : Finset ι → ℝ)
    (identity : ∀ J, p J = q J * ∏ j ∈ J, (r j)^2)
    (hq : ∀ J, 0 ≤ q J) (he : 0 < e) (hb : 0 < b) (hb' : b < 1)
    (ht : 0 < tilted q e) :
    loss b p ≤ (tilted q e)^b * (∏ j, (1+penalty b e (r j)))^(1-b) := by
  have pos : 0 < ∏ j, (1+penalty b e (r j)) :=
    prod_pos fun j _ => add_pos_of_pos_of_nonneg one_pos (penalty_nonneg he _)
  rw [← sum_penalty] at pos ⊢
  let a := fun (J : Finset ι) => q J * e^J.card
  let d := fun (J : Finset ι) => ∏ j ∈ J, penalty b e (r j)
  have a0 (J : Finset ι) : 0 ≤ a J := mul_nonneg (hq _) (pow_nonneg he.le _)
  have d0 (J : Finset ι) : 0 ≤ d J := prod_nonneg fun j _ => penalty_nonneg he _
  apply le_trans _ (interpolate_sum a d a0 d0 ht pos hb hb')
  unfold loss
  exact le_of_eq (sum_congr rfl fun J _ => by
    rw [identity J]
    exact tilt_one r J (q J) (hq J) he hb')
end Monitoring
