import Monitoring.Travel
import Monitoring.TwinAction
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Matrix exponential on the eigenvectors of the two-copy generator. -/
noncomputable section
namespace Monitoring
open Matrix
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem scalar_operator_exp (t : ℂ) :
    NormedSpace.exp ℂ (t • (1 : Operator D)) = Complex.exp t • (1 : Operator D) := by
  letI : SeminormedRing (Operator D) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Operator D) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Operator D) := Matrix.linftyOpNormedAlgebra
  simp only [Algebra.smul_def,Matrix.mul_one,Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.algebraMap_exp_comm (𝕂:=ℂ) (𝔸:=Operator D) t).symm

def repeatVector (X : Operator D) : DoubleOp D := Matrix.of fun i _ => pairVec X i

omit [DecidableEq D] [Fintype D] in
theorem repeat_injective : Function.Injective (repeatVector (D:=D)) := by
  intro X Y h
  ext i j
  exact congrFun (congrFun h (i,j)) (i,j)

omit [DecidableEq D] in
theorem repeat_action (A : DoubleOp D) (X : Operator D) :
    repeatVector (applyTwin A X) = A * repeatVector X := by
  ext i j
  rfl

theorem applyTwin_eigen (A : DoubleOp D) (X : Operator D) (z w : ℂ)
    (h : applyTwin A X = w • X) :
    applyTwin (NormedSpace.exp ℂ (z • A)) X = Complex.exp (z*w) • X := by
  have g : travels A (w • 1) (repeatVector X) := by
    rw [travels,← repeat_action,h,Matrix.mul_smul,Matrix.mul_one]
    rfl
  have he := travels_exp g z
  rw [travels,smul_smul,scalar_operator_exp,Matrix.mul_smul,Matrix.mul_one] at he
  apply repeat_injective
  rw [repeat_action,he]
  rfl

omit [DecidableEq D] in
theorem applyTwin_lin (A : DoubleOp D) (X Y : Operator D) :
    applyTwin A (X+Y) = applyTwin A X + applyTwin A Y := by
  have e : pairVec (X+Y) = pairVec X + pairVec Y := rfl
  ext i j
  simp only [applyTwin,e,of_apply,mulVec_add,Pi.add_apply,Matrix.add_apply]

omit [DecidableEq D] in
theorem applyTwin_diff (A : DoubleOp D) (X Y : Operator D) :
    applyTwin A (X-Y) = applyTwin A X - applyTwin A Y := by
  have e : pairVec (X-Y) = pairVec X - pairVec Y := rfl
  ext i j
  simp only [applyTwin,e,of_apply,mulVec_sub,Pi.sub_apply,Matrix.sub_apply]

end Monitoring
