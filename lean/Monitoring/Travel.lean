import Monitoring.TensorExp

/-! Passing a mark through a changing sequence of interfaces. -/
noncomputable section
namespace Monitoring
open Matrix Filter
open scoped Topology
variable {D T : Type*} [Fintype D] [DecidableEq D]

def travels (A B U : Operator D) := A * U = U * B

def markedOp (z : ℂ) (A : Operator D) : Operator D := NormedSpace.exp ℂ (z • A) - 1

variable {A B C U V : Operator D}

omit [DecidableEq D] in
theorem travels_comp (h : travels A B U) (g : travels B C V) : travels A C (U * V) := by
  unfold travels at *
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,g,← Matrix.mul_assoc]

omit [DecidableEq D] in
theorem travels_sum (s : Finset T) (K : T → Operator D)
    (h : ∀ i ∈ s, travels A B (K i)) : travels A B (∑ i ∈ s, K i) := by
  unfold travels at *
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl h

omit [DecidableEq D] in
theorem travels_scale (z : ℂ) (h : travels A B U) : travels A B (z • U) := by
  unfold travels at *
  rw [Matrix.mul_smul,Matrix.smul_mul,h]

omit [DecidableEq D] in
theorem travels_limit {l : Filter T} [l.NeBot] {X : T → Operator D}
    (hc : ∀ᶠ t in l, travels A B (X t)) (h : Filter.Tendsto X l (nhds U)) : travels A B U :=
  tendsto_nhds_unique_of_eventuallyEq ((tendsto_const_nhds (x:=A)).mul h)
    (h.mul (tendsto_const_nhds (x:=B))) hc

theorem travels_pow (h : travels A B U) (n : ℕ) : travels (A^n) (B^n) U := by
  unfold travels at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem operator_series (A : Operator D) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • A^n) (NormedSpace.exp ℂ A) := by
  letI : SeminormedRing (Operator D) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Operator D) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Operator D) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A

theorem travels_exp (h : travels A B U) (z : ℂ) :
    travels (NormedSpace.exp ℂ (z • A)) (NormedSpace.exp ℂ (z • B)) U := by
  have g : travels (z • A) (z • B) U := by
    unfold travels at *
    rw [Matrix.smul_mul,Matrix.mul_smul,h]
  have e := (operator_series (z • A)).mul_right U
  have f := (operator_series (z • B)).mul_left U
  have eq (n : ℕ) : (z • A)^n * U = U * (z • B)^n := travels_pow g n
  simp only [Matrix.smul_mul,eq] at e
  simp only [Matrix.mul_smul] at f
  exact e.unique f

theorem travels_mark (h : travels A B U) (z : ℂ) :
    travels (markedOp z A) (markedOp z B) U := by
  rw [travels,markedOp,markedOp,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  exact congrArg (· - U) (travels_exp h z)

theorem mark_through_empty (h : travels A 0 U) (z : ℂ) :
    markedOp z A * U = 0 := by
  have e := travels_mark h z
  simpa only [travels,markedOp,smul_zero,NormedSpace.exp_zero,sub_self,Matrix.mul_zero] using e

theorem mark_on_interface (h : travels A B U) (z : ℂ) (V : Operator D) :
    markedOp z A * (U * V) = U * (markedOp z B * V) := by
  rw [← Matrix.mul_assoc,show markedOp z A * U = _ from travels_mark h z,Matrix.mul_assoc]

end Monitoring
