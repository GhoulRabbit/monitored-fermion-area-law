import Monitoring.CovBlock

/-! The pure covariance projector is half of the Gram matrix of
Majorana insertions. Its kernel gives vector annihilation identities. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


open scoped ComplexOrder

def insertions (P : Oriented k) : Matrix (Occ k) (Mode k) ℂ :=
  Matrix.of fun J a => (chainMajorana a * reference P) J ()

theorem reference_one (P : Oriented k) : probabilityWeight (reference P) = 1 := by
  rw [reference,multiply_weight (unitOf P),empty_one]

theorem insertion_value (P : Oriented k) (a b : Mode k) :
    ((insertions P)ᴴ * insertions P) a b =
      (chainMajorana a * chainMajorana b * (reference P * (reference P)ᴴ)).trace := by
  have e : ((insertions P)ᴴ * insertions P) a b =
      ((chainMajorana a * reference P)ᴴ * (chainMajorana b * reference P)).trace := by
    rw [Matrix.trace,Fintype.sum_unique,diag_apply]
    rfl
  rw [e,conjTranspose_mul,chain_star,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem insertion_re (P : Oriented k) (a b : Mode k) :
    (((insertions P)ᴴ * insertions P) a b).re = if a = b then 1 else 0 := by
  split
  next e =>
    rw [e,insertion_value,cliff_square chain_relations,Matrix.one_mul]
    exact reference_one P
  next e =>
    have hv : ((insertions P)ᴴ * insertions P) a b =
        -((insertions P)ᴴ * insertions P) b a := by
      rw [insertion_value,insertion_value,cliff_cross chain_relations (Ne.symm e),
        Matrix.neg_mul,trace_neg]
    have h := congrArg (fun Q : Matrix (Mode k) (Mode k) ℂ => Q a b)
      (show ((insertions P)ᴴ * insertions P)ᴴ = (insertions P)ᴴ * insertions P by
        rw [conjTranspose_mul,conjTranspose_conjTranspose])
    have hw := congrArg Complex.re h
    simp only [conjTranspose_apply,Complex.star_def,Complex.conj_re] at hw
    have hn := congrArg Complex.re hv
    rw [Complex.neg_re] at hn
    linarith

theorem insertions_gram (P : Oriented k) :
    (insertions P)ᴴ * insertions P = (2:ℂ) • projection P := by
  rw [projection,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  ext a b
  apply Complex.ext
  · rw [insertion_re]
    simp [Matrix.one_apply,complexSkew,apply_ite Complex.re]
  rw [insertion_value]
  simp [Matrix.one_apply,complexSkew,skew,corr,reference_one,apply_ite Complex.im]

theorem insertion_project (P : Oriented k) :
    insertions P * projection P = insertions P := by
  have h : insertions P * (1 - projection P) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (insertions P)ᴴ,
      insertions_gram,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,projection_square,
      sub_self,smul_zero,Matrix.mul_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  exact h.symm

theorem acting (P : Oriented k) (v : Mode k → ℂ) (J : Occ k) :
    (lin v * reference P) J () = (insertions P *ᵥ v) J := by
  simp only [lin,Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,insertions,of_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem project_lin (P : Oriented k) (v : Mode k → ℂ) :
    lin (projection P *ᵥ v) * reference P = lin v * reference P := by
  ext J i
  cases i
  rw [acting,acting,mulVec_mulVec,insertion_project]

end Monitoring.Covariance
