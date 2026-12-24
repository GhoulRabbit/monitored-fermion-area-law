import Monitoring.FlipMain
import Monitoring.Proxy

/-! The covariance is the imaginary part of the normalized Majorana
Gram matrix. Each row has squared length at most one for any input. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

def corr (Y : Matrix (Occ k) E ℂ) (a b : Mode k) : ℝ :=
  (chainMajorana a * chainMajorana b * (Y * Yᴴ)).trace.im / probabilityWeight Y

theorem cross_imag (A B : Matrix (Occ k) E ℂ) :
    probabilityWeight (A - Complex.I • B) =
      probabilityWeight A + probabilityWeight B - 2 * (A * Bᴴ).trace.im := by
  have h : (B * Aᴴ).trace = star (A * Bᴴ).trace := by
    rw [← Matrix.trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [probabilityWeight,conjTranspose_sub,conjTranspose_smul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,h,
    Complex.star_def,map_sub,Complex.conj_I,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  ring

theorem lin_weight (v : Mode k → ℝ) (Y : Matrix (Occ k) E ℂ) :
    probabilityWeight (realLin v * Y) = Clip.mass v * probabilityWeight Y := by
  rw [probabilityWeight,conjTranspose_mul,real_adjoint,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc (realLin v),real_square,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,probabilityWeight]

theorem lin_moment (Y : Matrix (Occ k) E ℂ) (a : Mode k) (v : Mode k → ℝ)
    (hp : 0 < probabilityWeight Y) :
    (realLin v * Y * (chainMajorana a * Y)ᴴ).trace.im =
      (∑ b, v b * corr Y a b) * probabilityWeight Y := by
  rw [conjTranspose_mul,chain_star,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc (chainMajorana a),Matrix.mul_assoc (chainMajorana a * realLin v)]
  simp only [realLin,lin,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul,Complex.im_sum,Complex.im_ofReal_mul,
    corr,sum_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem row_le (Y : Matrix (Occ k) E ℂ) (a : Mode k) :
    ∑ b, (corr Y a b)^2 ≤ 1 := by
  rcases (Monitoring.weight_nn Y).eq_or_lt with h|h
  · simp [corr,← h]
  have e := Monitoring.weight_nn (realLin (corr Y a) * Y - Complex.I • (chainMajorana a * Y))
  have hw : chainMajorana a * (chainMajorana a)ᴴ = 1 := by
    rw [chain_star,cliff_square chain_relations]
  rw [cross_imag,lin_weight,multiply_weight hw,lin_moment Y a _ h,Clip.mass] at e
  simp only [← pow_two] at e
  apply le_of_mul_le_mul_right _ h
  linarith

end Monitoring.Covariance
