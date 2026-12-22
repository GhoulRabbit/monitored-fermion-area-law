import Monitoring.TensorExp
import Mathlib.Tactic.Abel

/-! The conservation law for quadratic generators on any finite block. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped Kronecker
variable {D I : Type*} [Fintype D] [DecidableEq D]

def crossPair (U V : Operator D) := U ⊗ₖ V + V ⊗ₖ U

omit [Fintype D] [DecidableEq D] in
theorem cross_symmetric (U V : Operator D) : crossPair U V = crossPair V U :=
  add_comm _ _

theorem cross_sub (U V W : Operator D) :
    crossPair (U-V) W = crossPair U W - crossPair V W := by
  unfold crossPair
  simp only [← copy_product,map_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem copy_bracket (H W : Operator D) :
    copyGenerator H * (W ⊗ₖ W) - (W ⊗ₖ W) * copyGenerator H =
      crossPair (H*W - W*H) W := by
  rw [cross_sub]
  change (H ⊗ₖ (1 : Operator D) + (1 : Operator D) ⊗ₖ H) * _ -
    _ * (H ⊗ₖ (1 : Operator D) + (1 : Operator D) ⊗ₖ H) = _
  rw [Matrix.add_mul,Matrix.mul_add]
  simp only [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,crossPair]

omit [DecidableEq D] in
theorem majorana_bracket (U V W : Operator D) :
    U*V*W - W*(U*V) = U*(V*W + W*V) - (U*W + W*U)*V := by
  rw [Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  abel

def blockG (s : Finset I) (W : I → Operator D) := ∑ i ∈ s, W i ⊗ₖ W i

variable [DecidableEq I]

def majoranaRelations (W : I → Operator D) : Prop :=
  ∀ i l, W i * W l + W l * W i = if l = i then 1 + 1 else 0

theorem block_quadratic {s : Finset I} {W : I → Operator D} (hW : majoranaRelations W)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    Commute (copyGenerator (W i * W j)) (blockG s W) := by
  have he (l : I) : crossPair (W i * W j * W l - W l * (W i * W j)) (W l) =
      (if l = j then crossPair (W i) (W j) + crossPair (W i) (W j) else 0) -
      (if l = i then crossPair (W i) (W j) + crossPair (W i) (W j) else 0) := by
    rw [majorana_bracket,hW j l,hW i l,cross_sub]
    have f (U V : Operator D) : crossPair (U+U) V = crossPair U V + crossPair U V := by
      simp only [crossPair,add_kronecker,kronecker_add]
      abel
    have z (U : Operator D) : crossPair 0 U = 0 := by simp [crossPair]
    split_ifs with h h' h'
    · subst l
      subst i
      simp [Matrix.mul_add,Matrix.add_mul]
    · subst l
      simp [Matrix.mul_add,f,z]
    · subst l
      simp [Matrix.add_mul,f,z,cross_symmetric (W j)]
    · simp [z]
  rw [Commute,SemiconjBy,← sub_eq_zero,blockG,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
  simp_rw [copy_bracket,he]
  rw [Finset.sum_sub_distrib]
  simp [hi,hj]

end Monitoring
