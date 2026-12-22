import Monitoring.SchmidtValue
/-! Swapping the A indices in two identical copies. A parity phase on one copy is harmless. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder Kronecker
variable {D J E : Type*} [Fintype D] [Fintype J] [Fintype E] [DecidableEq D]

theorem schmidt_columns (M : Matrix D J ℂ) (e : E ≃ J) :
    schmidtSum (M.submatrix id e) = schmidtSum M := by
  have h : leftRoot (M.submatrix id e) = leftRoot M := by
    symm
    apply (leftRoot_psd M).eq_sqrt_of_sq_eq
      (posSemidef_self_mul_conjTranspose (M.submatrix id e))
    rw [pow_two,leftRoot_sq,conjTranspose_submatrix,submatrix_mul_equiv]
    rfl
  unfold schmidtSum
  rw [h]

theorem schmidt_left_iso (M : Matrix D J ℂ) (U : Matrix D D ℂ) (h : Uᴴ * U = 1) :
    schmidtSum (U * M) = schmidtSum M := by
  have e : U * leftRoot M * Uᴴ = leftRoot (U * M) := by
    apply ((leftRoot_psd M).mul_mul_conjTranspose_same U).eq_sqrt_of_sq_eq
      (posSemidef_self_mul_conjTranspose _)
    rw [pow_two,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,h,
        Matrix.mul_one,Matrix.mul_assoc U,leftRoot_sq,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold schmidtSum
  rw [← e,trace_mul_cycle,h,Matrix.one_mul]

def twist (p : D → Bool) (q : J → Bool) (i : D × J) : ℂ :=
  if p i.1 = q i.2 then 1 else Complex.I

variable [DecidableEq J]

theorem twist_iso (p : D → Bool) (q : J → Bool) :
    (diagonal (twist p q))ᴴ * diagonal (twist p q) = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg diagonal
  funext i
  unfold twist
  rw [Pi.star_apply]
  split <;> simp [Complex.star_def]

def exchanged (M : Matrix D J ℂ) : Matrix (D × J) (D × J) ℂ :=
  Matrix.of fun i j => M j.1 i.2 * M i.1 j.2

def rotated (p : D → Bool) (q : J → Bool) (M : Matrix D J ℂ) :
    Matrix (D × J) (D × J) ℂ := diagonal (twist p q) * exchanged M

theorem exchange_schmidt (M : Matrix D J ℂ) :
    schmidtSum (exchanged M) = (schmidtSum M)^2 := by
  have he : exchanged M = (M ⊗ₖ Mᵀ).submatrix id (Equiv.prodComm D J) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _
  rw [he,schmidt_columns,schmidt_tensor,schmidt_transpose,pow_two]

theorem rotation_schmidt (p : D → Bool) (q : J → Bool) (M : Matrix D J ℂ) :
    schmidtSum (rotated p q M) = (schmidtSum M)^2 := by
  rw [rotated,schmidt_left_iso _ _ (twist_iso p q),exchange_schmidt]

end Monitoring
