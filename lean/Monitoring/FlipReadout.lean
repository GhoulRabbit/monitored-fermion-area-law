import Monitoring.FlipWitness

/-! Partial trace on a fixed spectator. A single column reads out all
Majorana correlations of one physical row. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped Kronecker ComplexOrder
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] {k : ℕ}

def piece (Y : Matrix (D × B) (D × B) ℂ) (a b : B) : Matrix D D ℂ :=
  Matrix.of fun i j => Y (i,a) (j,b)

def reducePhys (Y : Matrix (D × B) (D × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun a b => (piece Y a b).trace

omit [DecidableEq D] in
theorem slice_left (A : Matrix D D ℂ) (Y : Matrix (D × B) (D × B) ℂ) (a b : B) :
    piece ((A ⊗ₖ (1 : Matrix B B ℂ)) * Y) a b = A * piece Y a b := by
  ext i j
  simp [piece,mul_apply,Fintype.sum_prod_type,kronecker_apply,one_apply]

omit [DecidableEq D] in
theorem slice_right (A : Matrix D D ℂ) (Y : Matrix (D × B) (D × B) ℂ) (a b : B) :
    piece (Y * (A ⊗ₖ (1 : Matrix B B ℂ))) a b = piece Y a b * A := by
  ext i j
  simp [piece,mul_apply,Fintype.sum_prod_type,kronecker_apply,one_apply]

abbrev Auxiliary (k : ℕ) := Matrix (Occ k × Mode k) (Occ k × Mode k) ℂ

def readout (a : Mode k) (K : Mat k) (Y : Auxiliary k) :=
  reducePhys (((chainMajorana a * K) ⊗ₖ (1 : Matrix (Mode k) (Mode k) ℂ)) * Y *
    (Kᴴ ⊗ₖ (1 : Matrix (Mode k) (Mode k) ℂ)))

theorem readout_slice (a : Mode k) (K : Mat k) (Y : Auxiliary k) (b c : Mode k) :
    readout a K Y b c = (chainMajorana a * K * piece Y b c * Kᴴ).trace := by
  rw [readout,reducePhys,Matrix.of_apply,slice_right,slice_left]

def entry (K ρ : Mat k) (a b : Mode k) : ℂ :=
  (Kᴴ * chainMajorana a * K * chainMajorana b * ρ).trace

theorem readout_witness (a : Mode k) (K ρ : Mat k) :
    readout a K (witness a ρ) = col a (entry K ρ a) := by
  ext b c
  rw [readout_slice,col,Matrix.of_apply]
  split
  next h =>
    have e : piece (witness a ρ) b c = chainMajorana b * ρ := by
      ext i j
      simp [piece,witness,stack,h]
    rw [e,entry,trace_mul_comm _ Kᴴ]
    simp only [Matrix.mul_assoc]
  next h =>
    have e : piece (witness a ρ) b c = 0 := by
      ext i j
      simp [piece,witness,stack,h]
    rw [e,Matrix.mul_zero,Matrix.zero_mul,trace_zero]

theorem row_readout (a : Mode k) (K : Mat k) {E : Type*} [Fintype E]
    (X : Matrix (Occ k) E ℂ) :
    rowCost X K a ≤ schmidtSum (readout a K (witness a (X * Xᴴ))) := by
  rw [readout_witness,col_cost]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun b _ => ?_
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm (entry K (X * Xᴴ) a b)).trans
    (le_abs_self _))

end Monitoring.Sector
