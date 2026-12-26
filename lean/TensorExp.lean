import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic

/-! Lifting a single-record exponential to two identical copies. -/
noncomputable section
namespace Monitoring
open Matrix
open scoped Kronecker
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Operator (D : Type*) := Matrix D D ℂ
abbrev DoubleOp (D : Type*) := Operator (D × D)

def leftCopy : Operator D →+* DoubleOp D where
  toFun A := A ⊗ₖ (1 : Operator D)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' := fun A B => add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul,Matrix.one_mul]

def rightCopy : Operator D →+* DoubleOp D where
  toFun A := (1 : Operator D) ⊗ₖ A
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' := fun A B => kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul,Matrix.one_mul]

theorem map_copy_exp (f : Operator D →+* DoubleOp D) (hc : Continuous f) (A : Operator D) :
    f (NormedSpace.exp ℂ A) = NormedSpace.exp ℂ (f A) := by
  letI : SeminormedRing (Operator D) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Operator D) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Operator D) := Matrix.linftyOpNormedAlgebra
  letI : SeminormedRing (DoubleOp D) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (DoubleOp D) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (DoubleOp D) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.map_exp ℂ f hc A

theorem leftCopy_continuous : Continuous (leftCopy (D:=D)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun A : Operator D => A i.1 j.1 * (1 : Operator D) i.2 j.2)
  fun_prop

theorem rightCopy_continuous : Continuous (rightCopy (D:=D)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun A : Operator D => (1 : Operator D) i.1 j.1 * A i.2 j.2)
  fun_prop

def copyGenerator (H : Operator D) := leftCopy H + rightCopy H

theorem copy_product (A B : Operator D) : leftCopy A * rightCopy B = A ⊗ₖ B := by
  change (A ⊗ₖ (1 : Operator D)) * ((1 : Operator D) ⊗ₖ B) = _
  rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem copy_commute (A B : Operator D) : Commute (leftCopy A) (rightCopy B) := by
  rw [Commute,SemiconjBy,copy_product]
  change _ = ((1 : Operator D) ⊗ₖ B) * (A ⊗ₖ (1 : Operator D))
  rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem copy_exp (H : Operator D) : NormedSpace.exp ℂ (copyGenerator H) =
    (NormedSpace.exp ℂ H) ⊗ₖ (NormedSpace.exp ℂ H) := by
  rw [copyGenerator,Matrix.exp_add_of_commute ℂ _ _ (copy_commute H H),
      ← map_copy_exp _ leftCopy_continuous,← map_copy_exp _ rightCopy_continuous,
      copy_product]

end Monitoring
