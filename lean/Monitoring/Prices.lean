import Monitoring.Cut
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Real Finset
noncomputable section
namespace Monitoring

/-- Price for activating a bond in the holomorphic estimate. -/
def price (R h ν τ : ℝ) := exp ((2*R*h + 2*R^2*ν)*τ) / (R-1)

lemma discount_two : exp (-2) < 1/7 := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
  nlinarith [Real.exp_one_gt_d9]

lemma growth_half : exp (1/2) < 5/3 := by
  rw [Real.exp_half]
  exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])

variable {x a h ν R : ℝ}

theorem price_le (ha : 0 < a) (hR : 1 < R)
    (h₁ : 8*R*h + 8*R^2*ν ≤ a) :
    price R h ν (2/a) < (5/3)/(R-1) := by
  have ex : (2*R*h + 2*R^2*ν)*(2/a) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith
  exact div_lt_div_of_pos_right ((exp_le_exp.mpr ex).trans_lt growth_half) (by linarith)

theorem chain_tail (N : ℕ) (h : 0 ≤ x) (h' : x < 1) :
    (∑ k ∈ range N, ((k:ℝ)+1) * x ^ k) ≤ 1/(1-x)^2 := by
  have hx := sub_pos.mpr h'
  induction N with
  | zero => simpa using (show (0:ℝ) ≤ 1/(1-x)^2 by positivity)
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, zero_add, pow_zero, one_mul]
    calc
      _ = x * (∑ k ∈ range n, ((k:ℝ)+1)*x^k) +
        (∑ k ∈ range n, x^(k+1)) + 1 := by
        rw [mul_sum, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl ?_
        intro i _
        rw [pow_succ]
        ring
      _ ≤ x*(1/(1-x)^2) + x/(1-x) + 1 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih h) (geometric_cap n h h')) le_rfl
      _ = _ := by field_simp; ring

theorem chain_white (ha : 0 < a) (h₁ : 256*h + 8192*ν ≤ a) (N : ℕ) :
    let x := 4*(21/20)*price 32 h ν (2/a)
    0 < x ∧ x < 7/31 ∧
    (21/20)*(exp (-a*(2/a)) +
      (∑ k ∈ range (N+1), ((k:ℝ)+1) * x^k) - 1) < 1 := by
  let x := 4*(21/20)*price 32 h ν (2/a)
  have x0 : 0 < x := by unfold x price; positivity
  have q := price_le (R:=32) (h:=h) (ν:=ν) ha (by norm_num) (by linarith)
  have x1 : x < 7/31 := by unfold x; linarith
  refine ⟨x0,x1,?_⟩
  have b := chain_tail (N+1) x0.le (show x < 1 by linarith)
  have dist : (24/31:ℝ)^2 < (1-x)^2 := by
    have := show 0 < 7/31-x by linarith
    nlinarith [sq_nonneg (7/31-x)]
  have d := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<(24/31)^2) dist
  have st : -a*(2/a) = -2 := by field_simp; ring
  rw [st]
  change (21/20)*(exp (-2) + (∑ k ∈ range (N+1), ((k:ℝ)+1) * x^k) - 1) < 1
  linarith [discount_two]

theorem graph_white {D : ℝ} (hd : 1 ≤ D) (ha : 0 < a)
    (h₁ : 512*D*h + 32768*D^2*ν ≤ a) :
    let x := 16*(21/20)*D*price (64*D) h ν (2/a)
    0 < x ∧ x < 4/9 ∧
      (21/20)*(exp (-a*(2/a)) + x/(1-x)) < 99/100 := by
  let x := 16*(21/20)*D*price (64*D) h ν (2/a)
  have d0 : 0 < D := by linarith
  have d1 : 1 < 64*D := by linarith
  have x0 : 0 < x := by
    unfold x price
    have pp := sub_pos.mpr d1
    positivity
  have q := price_le (R:=64*D) (h:=h) (ν:=ν) ha d1 (by linarith)
  have x1 : x < 4/9 := by
    unfold x
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left q (by positivity))
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr d1)]
    linarith
  refine ⟨x0,x1,?_⟩
  have y : x/(1-x) < 4/5 := by
    rw [div_lt_iff₀ (by linarith : 0<1-x)]
    linarith
  have st : -a*(2/a) = -2 := by field_simp; ring
  rw [st]
  change (21/20)*(exp (-2) + x/(1-x)) < 99/100
  linarith [discount_two]

end Monitoring
