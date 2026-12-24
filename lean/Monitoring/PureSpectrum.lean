import Monitoring.CovMain

/-! A scalar multiple of a vacuum has the same normalized cut spectrum.
Unit reference indices may be removed without choosing any eigenbasis. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

variable {G : Type*} [Fintype G]

theorem scaled_spectrum {X : Matrix (Occ k) E ℂ} {Y : Matrix (Occ k) G ℂ} {p : ℝ}
    (hp : p ≠ 0) (he : X * Xᴴ = (p:ℂ) • (Y * Yᴴ))
    (hy : probabilityWeight Y = 1) (a : ℝ) :
    trajectoryEntropy a X = spectralRenyi a (values Y) := by
  have hw : probabilityWeight X = p := by
    rw [probabilityWeight,he,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,← probabilityWeight,
      hy,mul_one]
  have h0 : realDiag (fun i => p * values Y i) = (p : ℂ) • realDiag (values Y) := by
    ext i j
    by_cases ij : i = j <;> simp [realDiag,diagonal_apply,ij]
  have he' : basisOf X * realDiag (values X) * (basisOf X)ᴴ =
      basisOf Y * realDiag (fun i => p * values Y i) * (basisOf Y)ᴴ := by
    rw [← gram_eq,he,gram_eq Y,h0,Matrix.mul_smul,Matrix.smul_mul]
  have eq (f : ℝ → ℝ) : ∑ i, f (coefficients X i / p) = ∑ i, f (values Y i) := by
    have e := diag_unique (basis_left X) (basis_left Y) (basis_right X) (basis_right Y)
      he' (fun x => f (x / p))
    simpa only [mul_div_cancel_left₀ _ hp,values,coefficients] using e
  rw [trajectoryEntropy,hw,spectralRenyi,spectralRenyi]
  split
  · exact congrArg Neg.neg (eq (fun x => x * Real.log x))
  exact congrArg (fun y => Real.log y / (1-a)) (eq (fun x => x^a))

theorem scaled_gram (c : ℂ) (X : Matrix (Occ k) E ℂ) :
    (c • X) * (c • X)ᴴ = ((‖c‖^2 : ℝ):ℂ) • (X * Xᴴ) := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm c,
    Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

theorem block_vacuum (m n : ℕ) (P : Oriented (m+n)) :
    block m n (reference P) * (block m n (reference P))ᴴ =
      state m n P * (state m n P)ᴴ := by
  have fe (I : Occ (m+n)) : reference P I () = matrixOf P I ∅ := by
    simp [reference,emptyState,mul_apply]
  ext I J
  simp [block,state,slab,mul_apply,Fintype.sum_prod_type,fe]

theorem spectrum (m n : ℕ) (P : Oriented (m+n)) {c : ℂ} (hc : c ≠ 0) (a : ℝ) :
    trajectoryEntropy a (block m n (c • reference P)) =
      entropy a (part_herm m n P).eigenvalues := by
  have e : block m n (c • reference P) = c • block m n (reference P) := by
    ext i j
    rfl
  rw [e,← vacuum_all]
  exact scaled_spectrum (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
    (by rw [scaled_gram,block_vacuum,state]) (slab_one m n P ∅) _

end Monitoring.Pure
