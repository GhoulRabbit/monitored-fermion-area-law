import Monitoring.Doubly
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Data.Complex.BigOperators

noncomputable section
namespace Monitoring
open Finset Matrix ComplexConjugate
variable {D J : Type*} [Fintype D] [DecidableEq D] [Fintype J]

def moduli (U : Matrix D D ℂ) (i j : D) := Complex.normSq (U i j)

omit [Fintype D] [DecidableEq D] in
theorem gram_diag (Y : Matrix D J ℂ) (i : D) :
    (Y * Yᴴ) i i = ((∑ j, Complex.normSq (Y i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [conjTranspose_apply]
  exact Complex.mul_conj _

theorem unitary_mixing (V : Matrix.unitaryGroup D ℂ) : Mixing (moduli (V : Matrix D D ℂ)) := by
  let U : Matrix D D ℂ := V
  have a : U * Uᴴ = 1 := unitary.coe_mul_star_self _
  have b : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  refine ⟨fun _ _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    apply Complex.ofReal_injective
    change ((∑ j, Complex.normSq (U i j) : ℝ) : ℂ) = _
    rw [← gram_diag U i, a, one_apply_eq, Complex.ofReal_one]
  · intro j
    apply Complex.ofReal_injective
    have e := gram_diag Uᴴ j
    rw [conjTranspose_conjTranspose, b, one_apply_eq] at e
    simpa only [moduli, conjTranspose_apply, Complex.star_def, Complex.normSq_conj,
      Complex.ofReal_one, U] using e.symm

def diagR (x : D → ℝ) : Matrix D D ℂ := diagonal fun i => (x i : ℂ)

theorem sandwich_diag (U : Matrix D D ℂ) (x : D → ℝ) (i : D) :
    (U * diagR x * Uᴴ) i i = ((∑ j, moduli U i j * x j : ℝ) : ℂ) := by
  rw [mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [diagR, mul_diagonal, conjTranspose_apply, Complex.star_def,
    Complex.ofReal_mul, moduli, ← Complex.mul_conj]
  ring

def crossBlock (x : D → J → ℝ) : Matrix D J ℂ :=
  Matrix.of fun i j => Complex.I * (((x i j)/2 : ℝ) : ℂ)

omit [Fintype D] [DecidableEq D] in
theorem cross_diag (x : D → J → ℝ) (i : D) :
    (crossBlock x * (crossBlock x)ᴴ) i i = (((radius (x i) / 2)^2 : ℝ) : ℂ) := by
  rw [gram_diag, div_pow, radius_sq, Finset.sum_div]
  apply congrArg Complex.ofReal
  refine sum_congr rfl ?_
  intro j _
  simp only [crossBlock, Matrix.of_apply, map_mul, Complex.normSq_I, one_mul,
    Complex.normSq_ofReal, ← sq, div_pow]

omit [Fintype D] in
theorem diagR_sub (x : D → ℝ) :
    diagR x - diagonal (fun i => (x i : ℂ) * (x i : ℂ)) =
    diagR (fun i => x i * (1-x i)) := by
  unfold diagR
  rw [diagonal_sub]
  apply congrArg Matrix.diagonal
  funext i
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

variable {X : Matrix D D ℂ}

/-- The defect is diagonalized by the same unitary as the compression. -/
theorem defect (h : X.IsHermitian) :
    X - X * X = (h.eigenvectorUnitary : Matrix D D ℂ) *
      diagR (fun j => h.eigenvalues j * (1-h.eigenvalues j)) *
        (h.eigenvectorUnitary : Matrix D D ℂ)ᴴ := by
  let U : Matrix D D ℂ := h.eigenvectorUnitary
  have a : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  let x := h.eigenvalues
  let B := diagR x
  have e : X = U * B * Uᴴ := h.spectral_theorem
  have t : X * X = U * (B * B) * Uᴴ := by
    calc
      _ = (U * B * Uᴴ) * (U * B * Uᴴ) := congrArg₂ (·*·) e e
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U*B),
            a, Matrix.mul_one, Matrix.mul_assoc U B B]
  rw [t]
  conv_lhs => lhs; rw [e]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have v : B * B = diagonal (fun i => (x i : ℂ) * (x i : ℂ)) :=
    diagonal_mul_diagonal _
      _
  rw [v, show B - diagonal (fun i => (x i : ℂ) * (x i : ℂ)) =
    diagR (fun i => x i * (1-x i)) from diagR_sub x]

end Monitoring
