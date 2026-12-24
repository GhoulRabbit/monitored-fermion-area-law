import Monitoring.SectorBasis

/-! The sum of all generator conjugations is independent of the frame. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
variable {k : ℕ}

def twirl (X : Mat k) := ∑ i, turn i X

theorem twirl_word (I : Index k) :
    twirl (word I) = eigen k I.card • word I := by
  simp only [twirl,turn_word,← sum_smul,signature_sum]

theorem twirl_balanced (A B : Mat k) : pair (twirl A) B = pair A (twirl B) := by
  rw [twirl,twirl,pair_sum_left,pair_sum_right]
  exact sum_congr rfl fun _ _ => turn_balanced _ _ _

theorem twirl_expand (r : Mode k → ℝ) (X : Mat k) :
    realLin r * X * realLin r =
      ∑ a, ∑ b, ((r a : ℂ) * (r b : ℂ)) •
        (chainMajorana a * X * chainMajorana b) := by
  simp only [realLin,lin,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (r b : ℂ)]

theorem real_orth {R : Frame.Rows (Mode k) ℝ} (hr : R ∈ unitSet (Mode k) ℝ)
    (i j : Mode k) :
    ∑ a, (R a i : ℂ) * (R a j : ℂ) = if i = j then 1 else 0 := by
  have e := congrArg (fun M : Matrix (Mode k) (Mode k) ℝ => M i j)
    (Matrix.mul_eq_one_comm.mp (show Matrix.of R * (Matrix.of R)ᴴ = 1 from hr))
  simp only [mul_apply,conjTranspose_apply,star_trivial,of_apply,one_apply] at e
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,e,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero]

theorem twirl_frame {R : Frame.Rows (Mode k) ℝ} (hr : R ∈ unitSet (Mode k) ℝ)
    (X : Mat k) : ∑ i, realLin (R i) * X * realLin (R i) = twirl X := by
  simp_rw [twirl_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [← sum_smul,real_orth hr,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,
    if_true]
  rfl

def rotate (P : Oriented k) (A : Mat k) := matrixOf P * A * (matrixOf P)ᴴ

theorem rotate_mul (P : Oriented k) (A B : Mat k) :
    rotate P (A * B) = rotate P A * rotate P B := by
  simp only [rotate,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixOf P)ᴴ (matrixOf P),
    Matrix.mul_eq_one_comm.mp (unitOf P),Matrix.one_mul]

theorem rotate_generator (P : Oriented k) (i : Mode k) :
    rotate P (chainMajorana i) = realLin (P.val.2 i) :=
  (P.property.2 i).trans (mix_linear _ _)

theorem twirl_rotate (P : Oriented k) (A : Mat k) :
    twirl (rotate P A) = rotate P (twirl A) := by
  have h : rotate P (twirl A) = ∑ i, rotate P (turn i A) := by
    simp only [rotate,twirl,Matrix.mul_sum,Matrix.sum_mul]
  rw [h,← twirl_frame P.property.1.2]
  simp only [turn,rotate_mul,rotate_generator]

end Monitoring.Sector
