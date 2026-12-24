import Monitoring.ClipPowers

/-! The spectrum of a scaled, unitarily conjugated Gram matrix. Working
directly with the change of orthonormal basis avoids any choice of a common
ordering inside a multiple eigenspace. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J K : Type*} [Fintype D] [Fintype J] [Fintype K] [DecidableEq D]

def realDiag (x : D → ℝ) : Matrix D D ℂ := diagonal (fun i => (x i : ℂ))

theorem diag_intertwines {x y : D → ℝ} {W : Matrix D D ℂ}
    (h : realDiag x * W = W * realDiag y) (f : ℝ → ℝ) :
    realDiag (fun i => f (x i)) * W = W * realDiag (fun i => f (y i)) := by
  ext i j
  have e := congrArg (fun A : Matrix D D ℂ => A i j) h
  simp only [realDiag,diagonal_mul,mul_diagonal] at e ⊢
  by_cases w : W i j = 0
  · simp [w]
  rw [mul_comm (W i j)] at e
  have ex : x i = y j := Complex.ofReal_injective (mul_right_cancel₀ w e)
  rw [ex,mul_comm]

theorem diag_sum {x y : D → ℝ} {W : Matrix D D ℂ}
    (h : realDiag x * W = W * realDiag y) (hl : Wᴴ * W = 1) (hr : W * Wᴴ = 1)
    (f : ℝ → ℝ) : ∑ i, f (x i) = ∑ i, f (y i) := by
  have e := congrArg (fun A : Matrix D D ℂ => (A * Wᴴ).trace) (diag_intertwines h f)
  simp only [Matrix.mul_assoc,hr,Matrix.mul_one] at e
  rw [← Matrix.mul_assoc,trace_mul_cycle,hl,Matrix.one_mul] at e
  simp only [realDiag,trace_diagonal,← Complex.ofReal_sum] at e
  exact Complex.ofReal_injective e

theorem diag_unique {x y : D → ℝ} {U V : Matrix D D ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hu' : U * Uᴴ = 1) (hv' : V * Vᴴ = 1)
    (h : U * realDiag x * Uᴴ = V * realDiag y * Vᴴ) (f : ℝ → ℝ) :
    ∑ i, f (x i) = ∑ i, f (y i) := by
  apply diag_sum (W := Uᴴ * V) _ _ _ f
  · have e := congrArg (fun A : Matrix D D ℂ => Uᴴ * A * V) h
    simp only [Matrix.mul_assoc] at e
    rwa [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,hv,Matrix.mul_one,← Matrix.mul_assoc Uᴴ V] at e
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc U Uᴴ,hu',Matrix.one_mul,hv]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc V Vᴴ,hv',Matrix.one_mul,hu]

def values (M : Matrix D J ℂ) : D → ℝ := (posSemidef_self_mul_conjTranspose M).1.eigenvalues

theorem gram_eq (M : Matrix D J ℂ) :
    M * Mᴴ = basisOf M * realDiag (values M) * (basisOf M)ᴴ :=
  (posSemidef_self_mul_conjTranspose M).1.spectral_theorem

theorem power_gram (b : ℝ) {M : Matrix D J ℂ} {N : Matrix D K ℂ}
    {W : Matrix D D ℂ} {p : ℝ} (hp : 0 ≤ p)
    (hw : Wᴴ * W = 1) (hw' : W * Wᴴ = 1)
    (h : N * Nᴴ = (p : ℂ) • (W * (M * Mᴴ) * Wᴴ)) :
    schmidtPower (2*b) N = p^b * schmidtPower (2*b) M := by
  have h0 : realDiag (fun i => p * values M i) = (p : ℂ) • realDiag (values M) := by
    ext i j
    by_cases ij : i = j <;> simp [realDiag,diagonal_apply,ij]
  have he : basisOf N * realDiag (values N) * (basisOf N)ᴴ =
      (W * basisOf M) * realDiag (fun i => p * values M i) * (W * basisOf M)ᴴ := by
    rw [← gram_eq,h,gram_eq,h0,conjTranspose_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have l : (W * basisOf M)ᴴ * (W * basisOf M) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul,basis_left]
  have r : (W * basisOf M) * (W * basisOf M)ᴴ = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (basisOf M) (basisOf M)ᴴ,
      basis_right,Matrix.one_mul,hw']
  have e := diag_unique (basis_left N) l (basis_right N) r he (fun z => z^b)
  rw [power_eq,power_eq]
  refine e.trans ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => Real.mul_rpow hp
    ((posSemidef_self_mul_conjTranspose M).eigenvalues_nonneg i)

end Monitoring.Clip
