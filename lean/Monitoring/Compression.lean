import Monitoring.Gram
import Mathlib.Data.Matrix.Block

noncomputable section
namespace Monitoring
open Finset Matrix
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J]

/-- The two blocks used below are the restriction X and the cross
    correlations x, with Y = i x / 2 in the physical covariance. -/
def full (X : Matrix D D ℂ) (x : D → J → ℝ) (Z : Matrix J J ℂ) :=
  Matrix.fromBlocks X (crossBlock x) (crossBlock x)ᴴ Z

variable {X : Matrix D D ℂ} {x : D → J → ℝ} {Z : Matrix J J ℂ}

omit [DecidableEq D] in
theorem purity (h : full X x Z * full X x Z = full X x Z) :
    X - X * X = crossBlock x * (crossBlock x)ᴴ := by
  unfold full at h
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.1.symm)

theorem pure_spectrum (h : X.IsHermitian)
    (e : X - X * X = crossBlock x * (crossBlock x)ᴴ) (j : D) :
    0 ≤ h.eigenvalues j ∧ h.eigenvalues j ≤ 1 := by
  let U : Matrix D D ℂ := h.eigenvectorUnitary
  let d := fun k => h.eigenvalues k * (1 - h.eigenvalues k)
  let Y := crossBlock x
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have g : U * diagR d * Uᴴ = Y * Yᴴ := (defect h).symm.trans e
  have eq : diagR d = (Uᴴ * Y) * (Uᴴ * Y)ᴴ := by
    calc
      _ = Uᴴ * (U * diagR d * Uᴴ) * U := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc,
          hu, Matrix.mul_one]
      _ = _ := by rw [g, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  have diag : d j = ∑ k, Complex.normSq ((Uᴴ * Y) j k) := by
    apply Complex.ofReal_injective
    rw [← gram_diag, ← eq, diagR, diagonal_apply_eq]
  have pos : 0 ≤ h.eigenvalues j * (1 - h.eigenvalues j) :=
    show 0 ≤ d j from diag.symm ▸ sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  constructor <;> nlinarith [sq_nonneg (h.eigenvalues j), sq_nonneg (h.eigenvalues j-1)]

theorem compressed_row (h : X.IsHermitian)
    (e : X - X * X = crossBlock x * (crossBlock x)ᴴ) (i : D) :
    ∑ j, moduli (h.eigenvectorUnitary : Matrix D D ℂ) i j *
      (h.eigenvalues j * (1 - h.eigenvalues j)) = (radius (x i) / 2)^2 := by
  have eq := (defect h).symm.trans e
  have t := congrArg (fun M : Matrix D D ℂ => M i i) eq
  dsimp only at t
  rw [sandwich_diag, cross_diag] at t
  exact Complex.ofReal_injective t

theorem entropy_from_projection (h : X.IsHermitian)
    (p : full X x Z * full X x Z = full X x Z) {α : ℝ} (ha : 0 < α) :
    entropy α h.eigenvalues ≤ (prefactor α / 2) *
      ∑ i, (radius (x i) / 2) ^ (exponent α) :=
  (unitary_mixing h.eigenvectorUnitary).entropy_le ha (pure_spectrum h (purity p))
    (fun _ => radius_nonneg _) (compressed_row h (purity p))

end Monitoring
