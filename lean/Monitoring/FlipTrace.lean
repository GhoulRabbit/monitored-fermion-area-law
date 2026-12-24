import Monitoring.FlipWeights

/-! A matched pair of Majorana operators changes just one singular factor.
The expression remains valid when one or more factors vanish. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped symmDiff
variable {k : ℕ} {E : Type*} [Fintype E] {s : ℝ} {t : Data k}

theorem occ_adj (r : Box k) : (occDiag r)ᴴ = occDiag r := by
  ext I J
  by_cases h : I = J
  · subst J
    simp [occDiag]
  · simp [occDiag,diagonal_apply,h,Ne.symm h]

theorem frame_fold {K : Mat k} (eq : K = (s:ℂ) • normal chainMajorana t)
    (u : Mode k) :
    Kᴴ * realLin (t.1.val.2 u) * K * realLin (t.2.1.val.2 u) =
      ((s^2:ℝ):ℂ) • rotate t.2.1
        (diagonal fun J => (flipFactor t.2.2 u.1 J : ℂ)) := by
  change K = (s:ℂ) • (matrixOf t.1 * occDiag t.2.2 * (matrixOf t.2.1)ᴴ) at eq
  rw [← rotate_generator,← rotate_generator,← double_flip,eq]
  simp only [rotate,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    occ_adj,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,smul_smul,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_pow,pow_two,Complex.ofReal_mul]
  rw [← Matrix.mul_assoc (matrixOf t.1)ᴴ (matrixOf t.1),
      Matrix.mul_eq_one_comm.mp (unitOf t.1),Matrix.one_mul,
      ← Matrix.mul_assoc (matrixOf t.1)ᴴ (matrixOf t.1),
      Matrix.mul_eq_one_comm.mp (unitOf t.1),Matrix.one_mul,
      ← Matrix.mul_assoc (matrixOf t.2.1)ᴴ (matrixOf t.2.1),
      Matrix.mul_eq_one_comm.mp (unitOf t.2.1),Matrix.one_mul]

theorem diagonal_frame_trace (P : Oriented k) (g : Occ k → ℝ) (X : Matrix (Occ k) E ℂ) :
    (rotate P (diagonal fun I => (g I : ℂ)) * (X * Xᴴ)).trace =
      ((∑ I, g I * probabilities P X I : ℝ) : ℂ) := by
  rw [rotate,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (matrixOf P),
    Matrix.mul_assoc,Matrix.trace,Complex.ofReal_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [Matrix.diag_apply,diagonal_mul,probabilities_diag,Complex.ofReal_mul]

def paired (K ρ A B : Mat k) : ℝ := (Kᴴ * A * K * B * ρ).trace.re

theorem frame_toggle {K : Mat k} (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) (u : Mode k) :
    paired K (X * Xᴴ) (realLin (t.1.val.2 u)) (realLin (t.2.1.val.2 u)) =
      ∑ J, (occupation s t X).toggle u.1 J := by
  rw [paired,frame_fold eq,Matrix.smul_mul,trace_smul,smul_eq_mul,diagonal_frame_trace,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  simp only [Modes.toggle,occupation,ratios,flipFactor]
  ring

end Monitoring.Sector
