import Monitoring.RawSpatial
import Monitoring.Cut

/-! The sum over source rows has two terms for each site. Retaining
the maximum before summation gives a finite-chain refinement. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω C : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {b T H : ℝ}

variable {F : Type*} [Fintype F] {z q : ℝ}
    {Z : Ω → Matrix (Occ (m+n)) E ℂ}

def charge (m : ℕ) (x y : ℝ) := ∑ i : Fin m, max (x ^ (m-i.val)) y

theorem charge_le (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) :
    charge m x y ≤ x/(1-x) + m * y := by
  have he : (∑ i : Fin m, x ^ (m-i.val)) = ∑ j ∈ range m, x ^ (j+1) := by
    let d (i : Fin m) := m - i.val - 1
    refine Finset.sum_bij (fun i _ => d i) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_range]
      change m - i.val - 1 < m
      omega
    · intro i _ j _ h
      apply Fin.ext
      change m - i.val - 1 = m - j.val - 1 at h
      omega
    · intro j h
      rw [mem_range] at h
      refine ⟨⟨m-j-1,by omega⟩,mem_univ _,?_⟩
      simp only [d]
      omega
    · intro i _
      exact congrArg (fun n : ℕ => x ^ n) (by change m - i.val = m - i.val - 1 + 1; omega)
  refine le_trans (b:=∑ i : Fin m, (x^(m-i.val) + y)) ?_ ?_
  · exact sum_le_sum fun i _ => max_le (le_add_of_nonneg_right hy)
      (le_add_of_nonneg_left (pow_nonneg hx _))
  rw [sum_add_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (geometric_cap m hx hx') le_rfl

theorem charge_rows (m : ℕ) (x y : ℝ) :
    (∑ i : Mode m, max (x ^ (m-i.1.val)) y) = 2 * charge m x y := by
  simp only [Mode,Fintype.sum_prod_type,Fintype.sum_bool,charge,sum_add_distrib,two_mul]

variable [Inhabited F]

theorem rowEstimate.boundary_bound [IsProbabilityMeasure (bornMeasure ξ Z)]
    (hz0 : 0 ≤ z) (hz : entrywise Z)
    (ha : ∀ i, rowEstimate ξ Z z T i) (hb : 0 < b) :
    (∫ ω, boundary m n b (Z ω) ∂bornMeasure ξ Z) ≤
      2 * charge m (z^exponent b) (T^exponent b) := by
  have hf (i : Mode m) (_ : i ∈ univ) := row_int (ξ:=ξ) hz i (exponent_mem hb).1.le
  unfold boundary
  rw [integral_finset_sum _ hf,← charge_rows]
  exact sum_le_sum fun i _ => (ha i).power hz0 hz hb

theorem spatial.boundary_bound [IsProbabilityMeasure (bornMeasure ξ Z)]
    (ht : 0 ≤ T) (h : Discounts z q) (hz : entrywise Z)
    (ha : ∀ i, spatial C F ξ Z z q T i) (hb : 0 < b) :
    (∫ ω, boundary m n b (Z ω) ∂bornMeasure ξ Z) ≤
      2 * charge m (z^exponent b) (T^exponent b) :=
  rowEstimate.boundary_bound h.z0 hz (fun i => (ha i).mean ht h hz) hb

end Monitoring.Components
