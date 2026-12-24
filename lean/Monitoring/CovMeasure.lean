import Monitoring.CovBlock
import Monitoring.Area

/-! Row sums across the physical cut and the compressed spectral bound. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {s : Ω → ℝ} {u : Ω → Data (m+n)}
    {Y : Matrix (Occ (m+n)) E ℂ} {e b T H : ℝ}

theorem reference_entropy (m n : ℕ) (P : Oriented (m+n)) (hb : 0 < b) :
    entropy b (part_herm m n P).eigenvalues ≤
      (coefficient b / 2) * ∑ i, radius (across m n (reference P) i)^exponent b := by
  apply le_trans (entropy_from_projection (part_herm m n P) (pure m n P) hb)
  simp_rw [Real.div_rpow (radius_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← sum_div, coefficient]
  exact le_of_eq (by ring)

def vacuumFormula (m n : ℕ) (b : ℝ) : Prop :=
  ∀ P : Oriented (m+n), spectralRenyi b (values (slab m n (matrixOf P) ∅)) ≤
    entropy b (part_herm m n P).eigenvalues

theorem row_sum (m n : ℕ) (Z : Matrix (Occ (m+n)) E ℂ) (i : Mode m) :
    (∑ j, (across m n Z i j)^2) ≤ 1 := by
  refine le_trans ?_ (row_le Z (left m n i))
  let f := fun j => (corr Z (left m n i) j)^2
  change ∑ j, f (right m n j) ≤ ∑ j, f j
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)

theorem radius_le (m n : ℕ) (Z : Matrix (Occ (m+n)) E ℂ) (i : Mode m) :
    radius (across m n Z i) ≤ 1 := by
  simpa [radius] using Real.sqrt_le_sqrt (row_sum m n Z i)

theorem corr_measurable {Z : Ω → Matrix (Occ k) E ℂ}
    (hz : entrywise Z) (a b : Mode k) :
    Measurable (fun ω => corr (Z ω) a b) := by
  have hg := (constant_entries (chainMajorana a * chainMajorana b)).product
    (hz.product hz.adjoint)
  exact (Complex.continuous_im.measurable.comp
    (Finset.measurable_sum _ fun i _ => hg i i)).div (measurable_weight hz)

theorem ref_measurable (ht : Measurable u) :
    entrywise (fun ω => reference (u ω).1) :=
  (matrix_entries ht.fst).product (constant_entries _)

def discrepancy (m n : ℕ) (P : Oriented (m+n)) (Z : Matrix (Occ (m+n)) E ℂ)
    (i : Mode m) := ∑ j, (across m n (reference P) i j - across m n Z i j)^2

theorem discrepancy_nonneg (m n : ℕ) (P : Oriented (m+n)) (Z : Matrix (Occ (m+n)) E ℂ)
    (i : Mode m) : 0 ≤ discrepancy m n P Z i :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem discrepancy_le (m n : ℕ) (P : Oriented (m+n)) (Z : Matrix (Occ (m+n)) E ℂ)
    (i : Mode m) : discrepancy m n P Z i ≤ 4 := by
  refine le_trans (b := ∑ j, (2 * (across m n (reference P) i j)^2 +
    2 * (across m n Z i j)^2)) (sum_le_sum fun j _ => ?_) ?_
  · nlinarith [sq_nonneg (across m n (reference P) i j + across m n Z i j)]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [row_sum m n (reference P) i, row_sum m n Z i]

end Monitoring.Covariance
