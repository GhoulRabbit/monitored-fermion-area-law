import Monitoring.FlipTrace

/-! Contract both real frames against the same physical two-point matrix. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped symmDiff
variable {k : ℕ} {E : Type*} [Fintype E] {s : ℝ} {t : Data k}

def transfer (P T : Oriented k) : Matrix (Mode k) (Mode k) ℝ :=
  (Matrix.of P.val.2)ᴴ * Matrix.of T.val.2

theorem transfer_unit (P T : Oriented k) (a : Mode k) :
    ∑ b, (transfer P T a b)^2 = 1 := by
  have hu : Matrix.of P.val.2 * (Matrix.of P.val.2)ᴴ = 1 := P.property.1.2
  have hv : Matrix.of T.val.2 * (Matrix.of T.val.2)ᴴ = 1 := T.property.1.2
  have h : transfer P T * (transfer P T)ᴴ = 1 := by
    rw [transfer,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.of T.val.2),hv,Matrix.one_mul,
      Matrix.mul_eq_one_comm.mp hu]
  simpa only [Matrix.mul_apply,conjTranspose_apply,star_trivial,one_apply_eq,pow_two]
    using congrArg (fun B : Matrix (Mode k) (Mode k) ℝ => B a a) h

def coupling (K ρ : Mat k) (a b : Mode k) :=
  paired K ρ (chainMajorana a) (chainMajorana b)

theorem expand_pair (K ρ : Mat k) (p q : Mode k → ℝ) :
    paired K ρ (realLin p) (realLin q) =
      ∑ a, ∑ b, p a * q b * coupling K ρ a b := by
  simp only [coupling,paired,realLin,lin,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem pair_total (K ρ : Mat k) (P T : Oriented k) :
    ∑ u, paired K ρ (realLin (P.val.2 u)) (realLin (T.val.2 u)) =
      ∑ a, ∑ b, transfer P T a b * coupling K ρ a b := by
  simp_rw [expand_pair]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [transfer,Matrix.mul_apply,conjTranspose_apply,of_apply,star_trivial,sum_mul]

theorem flip_pair {K : Mat k} (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) :
    2 * (occupation s t X).flipSum =
      ∑ a, ∑ b, transfer t.1 t.2.1 a b * coupling K (X * Xᴴ) a b := by
  rw [← pair_total]
  simp_rw [frame_toggle eq]
  simp only [Mode,Fintype.sum_prod_type,Fintype.sum_bool,Modes.flipSum,← sum_add_distrib,
    two_mul]

end Monitoring.Sector
