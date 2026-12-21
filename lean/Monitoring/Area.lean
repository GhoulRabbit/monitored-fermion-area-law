import Monitoring.Expansion
import Monitoring.Compression

open Finset MeasureTheory Matrix
noncomputable section
namespace Monitoring

abbrev Rows (A : Finset ℕ) := (↥A) × Fin 2

def coefficient (α : ℝ) := prefactor α / (2 : ℝ) ^ exponent α

/-- With z the discount per horizontal bond and T the entire temporal
    discount, including a possible initial fraction of a layer. -/
def areaBound (L : ℕ) (A : Finset ℕ) (α z T : ℝ) :=
  coefficient α * ((cuts L A).card * (z ^ exponent α / (1-z ^ exponent α))
    + A.card * T ^ exponent α)

variable {A : Finset ℕ} {L : ℕ} {α z q T : ℝ}

theorem coefficient_pos (ha : 0 < α) : 0 < coefficient α :=
  div_pos (prefactor_pos ha) (Real.rpow_pos_of_pos (by norm_num) _)

theorem count_rows (f : ℕ → ℝ) :
    (∑ r : Rows A, f r.1.val) = 2 * ∑ i ∈ A, f i := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← mul_sum, sum_coe_sort]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Sum the two rows at each physical site; use the oriented cut
    estimate for the stationary contribution, and pay once per site
    for memory of the initial state. -/
theorem integrate_area (ha : 0 < α) (rangeA : ∀ i ∈ A, i < L)
    (hz : 0 ≤ z) (hz' : z < 1) (hT : 0 ≤ T)
    {S : Ω → ℝ} {F : Rows A → Ω → ℝ}
    (intS : Integrable S P) (intF : ∀ r, Integrable (F r) P)
    (upper : ∀ᵐ ω ∂P, S ω ≤ (coefficient α / 2) * ∑ r, F r ω)
    (each : ∀ r, (∫ ω, F r ω ∂P) ≤
      max (profile L A (z ^ exponent α) r.1.val) (T ^ exponent α)) :
    (∫ ω, S ω ∂P) ≤ areaBound L A α z T := by
  let d := exponent α
  have hd : 0 < d := (exponent_mem ha).1
  have h0 := Real.rpow_nonneg hz d
  have h1 : z ^ d < 1 := Real.rpow_lt_one hz hz' hd
  have cost := coefficient_pos ha
  have step (r : Rows A) :
      (∫ ω, F r ω ∂P) ≤ profile L A (z ^ d) r.1.val + T ^ d :=
    (each r).trans (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hT _))
      (le_add_of_nonneg_left (profile_nonneg h0)))
  have bound : (∑ i ∈ A, (profile L A (z ^ d) i + T ^ d)) ≤
      (cuts L A).card * (z ^ d / (1-z^d)) + A.card * T^d := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact add_le_add (sum_profile rangeA h0 h1) le_rfl
  have fit : ∀ r ∈ (univ : Finset (Rows A)), Integrable (F r) P := fun r _ => intF r
  calc
    _ ≤ ∫ ω, (coefficient α / 2) * ∑ r, F r ω ∂P :=
      integral_mono_ae intS ((integrable_finset_sum _ fit).const_mul _) upper
    _ = (coefficient α / 2) * ∑ r, ∫ ω, F r ω ∂P := by
      rw [integral_const_mul, integral_finset_sum _ fit]
    _ ≤ (coefficient α / 2) * ∑ r : Rows A, (profile L A (z^d) r.1.val + T^d) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => step r) (by positivity)
    _ = coefficient α * (∑ i ∈ A, (profile L A (z ^ d) i + T ^ d)) := by
      rw [count_rows (fun i => profile L A (z ^ d) i + T ^ d)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound cost.le

variable {J : Type*} [Fintype J]

theorem pure_entropy {X : Matrix (Rows A) (Rows A) ℂ}
    {x : Rows A → J → ℝ} {Z : Matrix J J ℂ}
    (h : X.IsHermitian) (p : full X x Z * full X x Z = full X x Z) (ha : 0 < α) :
    entropy α h.eigenvalues ≤ (coefficient α / 2) * ∑ r, radius (x r) ^ exponent α := by
  apply le_trans (entropy_from_projection h p ha)
  simp_rw [Real.div_rpow (radius_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← sum_div, coefficient]
  exact le_of_eq (by ring)

end Monitoring
