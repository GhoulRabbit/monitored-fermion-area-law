import Monitoring.CovSlab

/-! A complementary pair of left modes yields an exact relation
on the reduced density matrix, including the pure endpoints. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


theorem pair_conjugate (P : Oriented (m+n)) {v : Mode m → ℂ} {q : ℝ}
    (he : part m n P *ᵥ v = (q:ℂ) • v) :
    part m n P *ᵥ star v = ((1-q:ℝ):ℂ) • star v := by
  have h := congrArg star he
  rw [star_mulVec,(part_herm m n P).eq,← mulVec_transpose,part_flip,sub_mulVec,
    one_mulVec,star_smul,Complex.star_def,Complex.conj_ofReal] at h
  rw [← sub_sub_cancel (star v) (part m n P *ᵥ star v),h,
    Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

theorem row_equation (P : Oriented (m+n)) {v : Mode m → ℂ} {q : ℝ}
    (he : part m n P *ᵥ v = (q:ℂ) • v) :
    (q:ℂ) • ((state m n P)ᴴ * lin v) =
      -((lin (leak m n P v))ᵀ * (state m n P)ᴴ * occupationParity m) := by
  have f := column_equation P (pair_conjugate P he)
  have ls {k : ℕ} (z : Mode k → ℂ) : lin (star z) = (lin z)ᴴ := (lin_star _).symm
  rw [sub_sub_cancel,leak_star,lin_minus,ls,ls] at f
  have h := congrArg Matrix.conjTranspose f
  have t (A : Mat n) : (Aᴴᵀ)ᴴ = Aᵀ := by ext i j; simp
  rw [conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    conjTranspose_mul,transpose_neg,conjTranspose_neg,t,parity_adj,Complex.star_def,
    Complex.conj_ofReal,Matrix.neg_mul,Matrix.neg_mul] at h
  exact h

theorem balance (P : Oriented (m+n)) {v : Mode m → ℂ} {q : ℝ}
    (he : part m n P *ᵥ v = (q:ℂ) • v) :
    (q:ℂ) • (reduced m n P * lin v) = ((1-q:ℝ):ℂ) • (lin v * reduced m n P) := by
  let M := state m n P
  let A := lin v
  let B := (lin (leak m n P v))ᵀ
  let D := occupationParity m
  have aux : M * B = ((1-q:ℝ):ℂ) • (D * (A * M)) := by
    have g : ((1-q:ℝ):ℂ) • (A * M) = D * (M * B) := column_equation P he
    rw [← Matrix.mul_smul,g,← Matrix.mul_assoc,occupationParity_sq,Matrix.one_mul]
  have le : (q:ℂ) • (Mᴴ * A) = -(B * Mᴴ * D) := row_equation P he
  have hp : M * Mᴴ * D = D * (M * Mᴴ) := (parity_reduced m n P).symm
  have hf : D * A = -(A * D) := parity_lin v
  change (q:ℂ) • (M * Mᴴ * A) = ((1-q:ℝ):ℂ) • (A * (M * Mᴴ))
  rw [Matrix.mul_assoc,← Matrix.mul_smul,le,Matrix.mul_neg,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,aux,Matrix.smul_mul,Matrix.smul_mul,← smul_neg,
    ← Matrix.mul_assoc D A,hf,Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_mul,neg_neg,
    Matrix.mul_assoc _ M,Matrix.mul_assoc _ _ D,hp,Matrix.mul_assoc A,← Matrix.mul_assoc D D,
    occupationParity_sq,Matrix.one_mul]

end Monitoring.Covariance
