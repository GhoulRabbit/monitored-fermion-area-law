import Monitoring.CovBound

/-! Every real Majorana frame preserves total squared error, including at
a degenerate choice of singular coordinates. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]

def R (P : Oriented k) : Matrix (Mode k) (Mode k) ℝ := Matrix.of P.val.2
def aligned (P : Oriented k) (Y : Matrix (Occ k) E ℂ) := (matrixOf P)ᴴ * Y

theorem aligned_weight (P : Oriented k) (Y : Matrix (Occ k) E ℂ) :
    probabilityWeight (aligned P Y) = probabilityWeight Y := by
  apply multiply_weight
  rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp (unitOf P)]

theorem rotated_trace (P : Oriented k) (Y : Matrix (Occ k) E ℂ) (a b : Mode k) :
    (chainMajorana a * chainMajorana b * (aligned P Y * (aligned P Y)ᴴ)).trace =
    (realLin (P.val.2 a) * realLin (P.val.2 b) * (Y * Yᴴ)).trace := by
  rw [← rotate_generator,← rotate_generator,← rotate_mul,rotate,aligned,
    conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (matrixOf P)]
  simp only [Matrix.mul_assoc]

theorem transform (P : Oriented k) (Y : Matrix (Occ k) E ℂ) :
    Matrix.of (corr (aligned P Y)) = R P * Matrix.of (corr Y) * (R P)ᴴ := by
  ext a b
  rw [Matrix.of_apply,corr,rotated_trace,aligned_weight]
  simp only [realLin,lin,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Complex.im_sum,Complex.im_ofReal_mul,mul_sum,sum_div]
  simp only [R,Matrix.mul_apply,Matrix.of_apply,conjTranspose_apply,star_trivial,sum_mul,corr]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def energy (M : Matrix (Mode k) (Mode k) ℝ) := ∑ i, ∑ j, (M i j)^2

theorem energy_eq (M : Matrix (Mode k) (Mode k) ℝ) :
    energy M = (M * Mᴴ).trace := by
  simp only [energy,Matrix.trace,diag_apply,mul_apply,conjTranspose_apply,star_trivial,pow_two]

theorem energy_frame (P : Oriented k) (M : Matrix (Mode k) (Mode k) ℝ) :
    energy (R P * M * (R P)ᴴ) = energy M := by
  have hu : R P * (R P)ᴴ = 1 := P.property.1.2
  rw [energy_eq,energy_eq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R P)ᴴ (R P),Matrix.mul_eq_one_comm.mp hu,Matrix.one_mul,
    trace_mul_comm (R P)]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_eq_one_comm.mp hu,Matrix.mul_one]

def distanceSq {F : Type*} [Fintype F] (Y : Matrix (Occ k) E ℂ) (Z : Matrix (Occ k) F ℂ) :=
  ∑ i, ∑ j, (corr Y i j - corr Z i j)^2

theorem distance_frame {F : Type*} [Fintype F] (P : Oriented k)
    (Y : Matrix (Occ k) E ℂ) (Z : Matrix (Occ k) F ℂ) :
    distanceSq (aligned P Y) (aligned P Z) = distanceSq Y Z := by
  change energy (Matrix.of (corr (aligned P Y)) - Matrix.of (corr (aligned P Z))) =
    energy (Matrix.of (corr Y) - Matrix.of (corr Z))
  rw [transform,transform,← Matrix.sub_mul,← Matrix.mul_sub,energy_frame]

end Monitoring.Covariance
