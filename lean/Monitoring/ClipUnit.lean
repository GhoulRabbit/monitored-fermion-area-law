import Monitoring.ClipBlock

/-! Real linear combinations have Gram matrix equal to their squared
coefficient norm times the identity, also when every coefficient vanishes. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame
variable {k m n : ℕ}

def mass (v : Mode k → ℝ) := ∑ i, (v i)^2

theorem mass_nn (v : Mode k → ℝ) : 0 ≤ mass v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_total (m n : ℕ) (v : Mode (m+n) → ℝ) :
    mass (first m n v) + mass (second m n v) = mass v :=
  (mode_sum m n (fun i => v i ^ 2)).symm

theorem real_square (v : Mode k → ℝ) :
    realLin v * realLin v = (mass v : ℂ) • (1 : Mat k) := by
  have h := car_lin (fun i => (v i : ℂ)) (fun i => (v i : ℂ))
  ext i j
  have e := congrArg (fun M : Mat k => M i j) h
  simp only [realLin,mass,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,pow_two,Matrix.smul_apply,
    smul_eq_mul,Matrix.add_apply] at e ⊢
  linear_combination e / 2

theorem real_adjoint (v : Mode k → ℝ) : (realLin v)ᴴ = realLin v := by
  simp [realLin,lin_star]

theorem parity_unit (m : ℕ) :
    occupationParity m * (occupationParity m)ᴴ = 1 := by
  have e : (occupationParity m)ᴴ = occupationParity m := by
    simp [occupationParity,diagonal_conjTranspose]
  rw [e,occupationParity_sq]

def of_mode (m n : ℕ) (v : Mode (m+n) → ℝ) (hv : mass v = 1) :
    Split (Occ m) (Occ n) where
  L := realLin (first m n v)
  R := (realLin (second m n v))ᵀ
  Z := occupationParity m
  p := mass (first m n v)
  q := mass (second m n v)
  hp := mass_nn _
  hq := mass_nn _
  norm := (mass_total m n v).trans hv
  left := by rw [real_adjoint,real_square]
  parity := parity_unit m
  right := by rw [adj_transpose,real_adjoint,← transpose_mul,real_square,transpose_smul,transpose_one]

theorem mix_linear (R : Frame.Rows (Mode k) ℝ) (i : Mode k) :
    mix chainMajorana R i = realLin (R i) := by
  ext a b
  simp only [mix,realLin,lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,of_apply]

theorem mass_frame {R : Frame.Rows (Mode k) ℝ} (hr : R ∈ unitSet (Mode k) ℝ) (i : Mode k) :
    mass (R i) = 1 := by
  have e := congrArg (fun M : Matrix (Mode k) (Mode k) ℝ => M i i)
    (show Matrix.of R * (Matrix.of R)ᴴ = 1 from hr)
  simpa only [mass,mul_apply,conjTranspose_apply,star_trivial,of_apply,one_apply_eq,
    pow_two] using e

end Monitoring.Clip
