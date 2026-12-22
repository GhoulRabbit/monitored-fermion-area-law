import Monitoring.TensorExp
import Mathlib.Tactic.Ring

/-! Two-copy action in matrix coordinates. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped Kronecker
variable {D : Type*} [Fintype D]

def pairVec (X : Operator D) (i : D × D) := X i.1 i.2

omit [Fintype D] in
theorem pairVec_injective : Function.Injective (pairVec (D:=D)) := by
  intro A B e
  ext i j
  exact congrFun e (i,j)

def applyTwin (F : DoubleOp D) (X : Operator D) : Operator D :=
  Matrix.of fun i j => (F *ᵥ pairVec X) (i,j)

theorem pairVec_apply (F : DoubleOp D) (X : Operator D) :
    pairVec (applyTwin F X) = F *ᵥ pairVec X := rfl

theorem applyTwin_mul (F G : DoubleOp D) (X : Operator D) :
    applyTwin (F * G) X = applyTwin F (applyTwin G X) := by
  apply pairVec_injective
  rw [pairVec_apply,pairVec_apply,pairVec_apply,mulVec_mulVec]

theorem applyTwin_add (F G : DoubleOp D) (X : Operator D) :
    applyTwin (F + G) X = applyTwin F X + applyTwin G X := by
  ext a b
  simp [applyTwin,add_mulVec]

theorem applyTwin_sub (F G : DoubleOp D) (X : Operator D) :
    applyTwin (F - G) X = applyTwin F X - applyTwin G X := by
  ext a b
  simp [applyTwin,sub_mulVec]

theorem applyTwin_smul (z : ℂ) (F : DoubleOp D) (X : Operator D) :
    applyTwin (z • F) X = z • applyTwin F X := by
  ext a b
  simp [applyTwin,smul_mulVec_assoc]

theorem applyTwin_kron (A B X : Operator D) : applyTwin (A ⊗ₖ B) X = A * X * Bᵀ := by
  ext a b
  simp only [applyTwin,of_apply,mulVec,dotProduct,Fintype.sum_prod_type,
    kronecker_apply,pairVec,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq D]

theorem applyTwin_one (X : Operator D) : applyTwin 1 X = X := by
  apply pairVec_injective
  rw [pairVec_apply,one_mulVec]

end Monitoring
