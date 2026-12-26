import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
/-! A finite polar factorization valid for zero singular values and rectangular matrices. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D]

theorem conj_diag_mul (U : Matrix D D ℂ) (hu : Uᴴ * U = 1) (x y : D → ℂ) :
    (U * diagonal x * Uᴴ) * (U * diagonal y * Uᴴ) =
    U * diagonal (fun i => x i * y i) * Uᴴ := by
  rw [← diagonal_mul_diagonal,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,
      hu,Matrix.mul_one,Matrix.mul_assoc U]

theorem partial_inverse {P : Matrix D D ℂ} (hp : P.PosSemidef) :
    ∃ R : Matrix D D ℂ, R.PosSemidef ∧ R * (P * P) = P := by
  let U : Matrix D D ℂ := hp.1.eigenvectorUnitary
  let x : D → ℂ := fun i => (hp.1.eigenvalues i : ℂ)
  let y : D → ℂ := fun i => ((hp.1.eigenvalues i)⁻¹ : ℝ)
  have he : P = U * diagonal x * Uᴴ := hp.1.spectral_theorem
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have hy : (diagonal y).PosSemidef := by
    exact posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (hp.eigenvalues_nonneg i),rfl⟩
  refine ⟨_,hy.mul_mul_conjTranspose_same U,?_⟩
  have e (i : D) : y i * (x i * x i) = x i := by
    have hi : y i = (x i)⁻¹ := Complex.ofReal_inv _
    rw [hi,← mul_assoc]
    by_cases hi' : x i = 0
    · simp [hi']
    · rw [inv_mul_cancel₀ hi',one_mul]
  rw [he,conj_diag_mul U hu,conj_diag_mul U hu,show (fun i => y i * (x i*x i)) = x from funext e]

def leftRoot (M : Matrix D J ℂ) := (posSemidef_self_mul_conjTranspose M).sqrt

theorem leftRoot_sq (M : Matrix D J ℂ) : leftRoot M * leftRoot M = M * Mᴴ :=
  (posSemidef_self_mul_conjTranspose M).sqrt_mul_self

theorem leftRoot_psd (M : Matrix D J ℂ) : (leftRoot M).PosSemidef :=
  (posSemidef_self_mul_conjTranspose M).posSemidef_sqrt

theorem polar_data (M : Matrix D J ℂ) :
    ∃ R : Matrix D D ℂ, R.PosSemidef ∧ R * (M * Mᴴ) = leftRoot M ∧
      (M * Mᴴ) * R = leftRoot M ∧ leftRoot M * R * M = M := by
  obtain ⟨R,hR,he⟩ := partial_inverse (leftRoot_psd M)
  rw [leftRoot_sq] at he
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hR.1.eq,(posSemidef_self_mul_conjTranspose M).1.eq,
    (leftRoot_psd M).1.eq] at he'
  refine ⟨R,hR,he,he',?_⟩
  have h : (leftRoot M * R - 1) * (M * Mᴴ) = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (leftRoot M) R,he,leftRoot_sq,sub_self]
  rw [mul_self_mul_conjTranspose_eq_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h
  exact h

variable [DecidableEq J]

theorem root_other (M : Matrix D J ℂ) :
    ∃ R : Matrix D D ℂ, R.PosSemidef ∧ R * (M * Mᴴ) = leftRoot M ∧
      Mᴴ * R * M = (posSemidef_conjTranspose_mul_self M).sqrt := by
  obtain ⟨R,hR,he,he',hu⟩ := polar_data M
  refine ⟨R,hR,he,(hR.conjTranspose_mul_mul_same M).eq_sqrt_of_sq_eq
    (posSemidef_conjTranspose_mul_self M) ?_⟩
  rw [pow_two]
  calc
    _ = Mᴴ * ((R * (M * Mᴴ)) * R * M) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he,hu]

theorem trace_root_other (M : Matrix D J ℂ) :
    (posSemidef_conjTranspose_mul_self M).sqrt.trace = (leftRoot M).trace := by
  obtain ⟨R,_,he,hr⟩ := root_other M
  rw [← hr,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,← he]

end Monitoring
