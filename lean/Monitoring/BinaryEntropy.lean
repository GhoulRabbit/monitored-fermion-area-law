import Monitoring.Row
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity

open Real
noncomputable section
namespace Monitoring

/-- Binary Rényi entropy, with the continuous convention at order one. -/
def binary (α x : ℝ) :=
  if α = 1 then -(x * log x + (1-x) * log (1-x))
  else log (x ^ α + (1-x) ^ α) / (1-α)

def exponent (α : ℝ) := min 1 (2 * α)
def prefactor (α : ℝ) := if α < 1/2 then (2 : ℝ) ^ α / (1-α) else 2

variable {α x y : ℝ}

theorem exponent_mem (ha : 0 < α) : 0 < exponent α ∧ exponent α ≤ 1 :=
  ⟨lt_min one_pos (by positivity), min_le_left _ _⟩

theorem prefactor_pos (ha : 0 < α) : 0 < prefactor α := by
  unfold prefactor
  split
  · exact div_pos (by positivity) (by linarith)
  · norm_num

lemma root_gap (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y = 1) :
    √x + √y - 1 ≤ √(x*y) := by
  have a : √x ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show x ≤ 1 by linarith)
  have b : √y ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show y ≤ 1 by linarith)
  rw [Real.sqrt_mul hx]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma shannon_point (hx : 0 ≤ x) : -(x * log x) ≤ 2 * (√x - x) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have a : 0 < √x := Real.sqrt_pos.mpr h
  have t := log_le_sub_one_of_pos (inv_pos.mpr a)
  rw [log_inv, log_sqrt hx] at t
  have v : x * (√x)⁻¹ = √x := (mul_inv_eq_iff_eq_mul₀ a.ne').mpr
    (Real.mul_self_sqrt hx).symm
  nlinarith [mul_le_mul_of_nonneg_left t hx]

lemma shannon_cap (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) :
    -(x*log x+y*log y) ≤ 2 * √(x*y) := by
  linarith [shannon_point hx, shannon_point hy, root_gap hx hy hxy]

lemma interpolate (hx : 0 ≤ x) (ha : 1/2 ≤ α) (hb : α < 1) :
    x ^ α ≤ (2-2*α)*√x + (2*α-1)*x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, Real.zero_rpow (show α ≠ 0 by linarith)]
  have t := convexOn_exp.2 (Set.mem_univ (log x * (1/2 : ℝ)))
    (Set.mem_univ (log x)) (show 0 ≤ 2-2*α by linarith)
    (show 0 ≤ 2*α-1 by linarith) (by ring)
  simp only [smul_eq_mul] at t
  rw [show (2-2*α)*(log x*(1/2))+(2*α-1)*log x = log x * α by ring,
      Real.exp_log h, ← Real.rpow_def_of_pos h, ← Real.rpow_def_of_pos h,
      ← Real.sqrt_eq_rpow] at t
  exact t

lemma below_one (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1)
    (ha : 1/2 ≤ α) (hb : α < 1) :
    log (x^α+y^α) / (1-α) ≤ 2 * √(x*y) := by
  have pos : 0 < x ^ α + y ^ α := by
    rcases hx.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx _)
        (Real.rpow_pos_of_pos (by linarith) _)
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _) (Real.rpow_nonneg hy _)
  rw [div_le_iff₀ (sub_pos.mpr hb)]
  apply le_trans (Real.log_le_sub_one_of_pos pos)
  have t := mul_le_mul_of_nonneg_left (root_gap hx hy hxy) (show 0 ≤ 2-2*α by linarith)
  linarith [interpolate hx ha hb, interpolate hy ha hb,
    congrArg (fun v => (2*α-1) * v) hxy]

lemma exp_order (hx : 0 ≤ x) (ha : 0 < α) :
    x * exp (log x * (α-1)) = x ^ α := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, Real.zero_rpow ha.ne']
  rw [Real.rpow_def_of_pos h, show log x * α = log x + log x * (α-1) by ring,
    Real.exp_add, Real.exp_log h]

lemma above_one (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) (ha : 1 < α) :
    log (x^α+y^α) / (1-α) ≤ 2 * √(x*y) := by
  have t := convexOn_exp.2 (Set.mem_univ (log x * (α-1)))
    (Set.mem_univ (log y * (α-1))) hx hy hxy
  have a := lt_trans one_pos ha
  simp only [smul_eq_mul, exp_order hx a, exp_order hy a] at t
  have l := Real.log_le_log (Real.exp_pos _) t
  rw [Real.log_exp] at l
  apply le_trans _ (shannon_cap hx hy hxy)
  rw [div_le_iff_of_neg (sub_neg.mpr ha)]
  linarith

lemma small_order (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1)
    (ha : 0 < α) (hb : α < 1/2) (h : x ≤ y) :
    log (x^α+y^α) / (1-α) ≤ ((2 : ℝ)^α / (1-α)) * (x*y)^α := by
  have yy := Real.rpow_le_one hy (show y ≤ 1 by linarith) ha.le
  have pos : 0 < x ^ α + y ^ α :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx _)
      (Real.rpow_pos_of_pos (by linarith) _)
  rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) (mul_nonneg hx hy)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply le_trans (Real.log_le_sub_one_of_pos pos)
  apply le_trans (show x^α + y^α - 1 ≤ x^α by linarith)
  exact Real.rpow_le_rpow hx (by nlinarith [mul_nonneg hx (show 0 ≤ 2*y-1 by linarith)]) ha.le

theorem binary_bound (ha : 0 < α) (hx : 0 ≤ x) (h' : x ≤ 1) :
    binary α x ≤ prefactor α * (x * (1-x)) ^ (exponent α / 2) := by
  have hy : 0 ≤ 1-x := sub_nonneg.mpr h'
  have e : x + (1-x) = 1 := by ring
  unfold binary prefactor exponent
  by_cases h : α < 1/2
  · rw [if_pos h, if_neg (show α ≠ 1 by linarith), min_eq_right (by linarith : 2*α ≤ 1),
      show 2*α/2=α by ring]
    rcases le_total x (1-x) with left|right
    · exact small_order hx hy e ha h left
    · rw [add_comm (x^α), mul_comm x (1-x)]
      exact small_order hy hx (by linarith) ha h right
  rw [if_neg h, min_eq_left (by linarith : 1 ≤ 2*α), ← Real.sqrt_eq_rpow]
  rcases lt_trichotomy α 1 with lt|eq|gt
  · rw [if_neg lt.ne]
    exact below_one hx hy e (le_of_not_gt h) lt
  · rw [if_pos eq]
    exact shannon_cap hx hy e
  · rw [if_neg gt.ne']
    exact above_one hx hy e gt

end Monitoring
