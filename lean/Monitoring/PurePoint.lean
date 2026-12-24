import Monitoring.PureAction
import Monitoring.PureSpectrum

/-! An entropy bound on each record without a comparison error.
The zero vector contributes zero with the library's zero-weight convention. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

theorem corr_scale {c : ℂ} (hc : c ≠ 0) (X : Matrix (Occ k) E ℂ) :
    corr (c • X) = corr X := by
  funext i j
  rw [corr,corr,probabilityWeight,scaled_gram,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.im_ofReal_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)),probabilityWeight]

theorem unit_reference (P : Oriented k) : probabilityWeight (reference P) = 1 := by
  rw [reference,multiply_weight (unitOf P),empty_one]

theorem no_weight {a : ℝ} (ha : 0 < a)
    {Y : Matrix (Occ k) E ℂ} (h : probabilityWeight Y = 0) :
    trajectoryEntropy a Y = 0 := by
  simp [trajectoryEntropy,spectralRenyi,h,Real.zero_rpow ha.ne']

theorem boundary_nonneg (m n : ℕ) (a : ℝ) (Y : Matrix (Occ (m+n)) E ℂ) :
    0 ≤ boundary m n a Y :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (radius_nonneg _) _

theorem vacuum_bound (m n : ℕ) {a : ℝ} (ha : 0 < a) (P : Oriented (m+n)) (c : ℂ) :
    trajectoryEntropy a (block m n (c • reference P)) ≤
      (coefficient a / 2) * boundary m n a (c • reference P) := by
  by_cases h : c = 0
  · rw [h,zero_smul,no_weight ha (by rw [block_weight]; simp [probabilityWeight])]
    exact mul_nonneg (half_pos (coefficient_pos ha)).le (boundary_nonneg _ _ _ _)
  rw [spectrum m n P h a]
  have e : boundary m n a (c • reference P) = boundary m n a (reference P) := by
    have eq (i : Mode m) : across m n (c • reference P) i = across m n (reference P) i := by
      funext j
      rw [across,corr_scale h,across]
    simp only [boundary,eq]
  rw [e]
  exact reference_entropy m n P ha

theorem record_bound {A : Mat (m+n)} {a : ℝ} (ha : 0 < a)
    (h : rowsOf A ∈ closure (admits chainMajorana)) (P : Oriented (m+n)) :
    observed m n a A (reference P) ≤
      (coefficient a / 2) * boundary m n a (A * reference P) := by
  obtain ⟨Q,c,he⟩ := preserves h P
  rw [observed,he]
  exact vacuum_bound m n ha Q c

end Monitoring.Pure
