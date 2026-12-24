import Monitoring.FlipMain

/-! Partial trace after a physical unitary is contractive for the trace
norm, including non-Hermitian matrices and singular spectator tests. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

variable {D B : Type*} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]

omit [DecidableEq B] in
theorem trace_piece (M : Matrix (D × B) (D × B) ℂ) (U : Matrix B B ℂ) :
    (reducePhys M * U).trace = (M * ((1 : Matrix D D ℂ) ⊗ₖ U)).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,reducePhys,piece,Matrix.of_apply,
    Fintype.sum_prod_type,kronecker_apply,one_apply,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_mul]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  simp

theorem unit_tensor {U : Matrix B B ℂ} (hu : leftContraction U) :
    leftContraction ((1 : Matrix D D ℂ) ⊗ₖ U) := by
  rw [leftContraction,adj_tensor,conjTranspose_one,← mul_kronecker_mul,Matrix.mul_one]
  have e : (1 : Matrix (D × B) (D × B) ℂ) - ((1 : Matrix D D ℂ) ⊗ₖ (U * Uᴴ)) =
      (1 : Matrix D D ℂ) ⊗ₖ (1 - U * Uᴴ) := by
    rw [← one_kronecker_one]
    ext ⟨i,u⟩ ⟨j,w⟩
    simp only [Matrix.sub_apply,kronecker_apply,mul_sub]
  rw [e]
  exact positive_tensor PosSemidef.one hu

theorem reduced_cost (M : Matrix (D × B) (D × B) ℂ) :
    schmidtSum (reducePhys M) ≤ schmidtSum M := by
  obtain ⟨U,hu,_,he⟩ := polar_witness (reducePhys M)
  have r := schmidt_dual M (unit_tensor hu)
  rwa [adj_tensor,conjTranspose_one,← trace_piece,he] at r

def oneLeg (a : Mode k) (D : Auxiliary k) :=
  reducePhys ((chainMajorana a ⊗ₖ (1 : Matrix (Mode k) (Mode k) ℂ)) * D)

theorem oneLeg_cost (a : Mode k) (M : Auxiliary k) :
    schmidtSum (oneLeg a M) ≤ schmidtSum M := by
  refine (reduced_cost _).trans_eq (schmidt_left_iso M _ ?_)
  rw [adj_tensor,chain_star,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,
    cliff_square chain_relations,one_kronecker_one]

end Monitoring.Components
