import RefineStationary

/-!
# Deterministic energy of the interval-average controls

Energy is the time-weighted sum of the squared entries with fixed
nonnegative channel weights. It is bounded using only the spectral caps.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ} {rs : List (ℝ × Fin k)}

abbrev Coord (J : Type) (k : ℕ) := J × Occ k × Occ k

def value (D : J → Channel k) (z : Coord J k) (u v : ℝ) :=
  (D z.1).matrix u v z.2.2 z.2.1

def factor (D : J → Channel k) (z : Coord J k) :=
  2 * dim k ^ 2 * (dim k ^ 2 * (D z.1).weight)

def cap (D : J → Channel k) := ∑ z : Coord J k, factor D z * (D z.1).B ^ 2
def scale (D : J → Channel k) := ∑ z : Coord J k, factor D z

def energy (D : J → Channel k) (u v : ℝ) :=
  ∑ z : Coord J k, factor D z * ((v-u) * ‖value D z u v‖ ^ 2)

def spread (D : J → Channel k) (a b u v : ℝ) :=
  ∑ z : Coord J k, factor D z * ((v-u) * ‖value D z u v - value D z a b‖ ^ 2)

omit [Fintype J] in
theorem factor_nonnegative (D : J → Channel k) (z : Coord J k) : 0 ≤ factor D z := by
  have hp := (D z.1).weight_nonneg
  unfold factor
  positivity

theorem scale_nonnegative (D : J → Channel k) : 0 ≤ scale D :=
  sum_nonneg fun z _ => factor_nonnegative D z

omit [Fintype J] in
theorem value_bound (D : J → Channel k) (z : Coord J k) (u v : ℝ) :
    ‖value D z u v‖ ≤ (D z.1).B := by
  let S := (D z.1).coeff u v
  change ‖generator S.U S.value z.2.2 z.2.1‖ ≤ _
  rw [generator,rotate_entry]
  calc
    _ ≤ ∑ i, ‖S.U z.2.2 i‖ * ‖S.U z.2.1 i‖ * (D z.1).B := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,mul_right_comm]
      exact mul_le_mul_of_nonneg_left (S.bound i) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (D z.1).B_nonneg (row_products S.right _ _)

theorem energy_bound (D : J → Channel k) (h : u ≤ v) :
    energy D u v ≤ cap D * (v-u) := by
  rw [cap,Finset.sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [mul_comm (v-u),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (value_bound D z u v) 2)
    (factor_nonnegative D z)) (sub_nonneg.mpr h)

theorem spread_nonnegative (D : J → Channel k) (a b : ℝ) (h : u ≤ v) :
    0 ≤ spread D a b u v :=
  sum_nonneg fun z _ => mul_nonneg (factor_nonnegative D z)
    (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

theorem localCost_sum (D : J → Channel k) (a b u v : ℝ) :
    localCost D a b u v = ∑ z : Coord J k,
      factor D z * ((v-u) * ‖value D z u v - value D z a b‖) := by
  simp only [localCost,Refine.size,Matrix.sub_apply,Fintype.sum_prod_type,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  unfold factor value
  ring

theorem localCost_nonnegative (D : J → Channel k) (a b : ℝ) (h : u ≤ v) :
    0 ≤ localCost D a b u v := by
  rw [localCost_sum]
  exact sum_nonneg fun z _ => mul_nonneg (factor_nonnegative D z)
    (mul_nonneg (sub_nonneg.mpr h) (norm_nonneg _))

theorem localCost_young (D : J → Channel k) (a b : ℝ) (h : u ≤ v) (x : ℝ) :
    2*x*localCost D a b u v ≤ x^2 * scale D * (v-u) + spread D a b u v := by
  rw [localCost_sum,scale,spread,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,
    ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hh := mul_nonneg (mul_nonneg (factor_nonnegative D z) (sub_nonneg.mpr h))
    (sq_nonneg (x - ‖value D z u v - value D z a b‖))
  linarith only [hh]

end Monitoring.Refine
