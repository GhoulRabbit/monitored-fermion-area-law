import Monitoring.RecordValue
/-! Midpoint concavity of the trace of the square root on Gram matrices. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder
variable {D J E F : Type*} [Fintype J]

theorem diag_control [Fintype D] (V : Matrix D D ℂ) (i : D) :
    (V i i).re ^ 2 ≤ ((V * Vᴴ) i i).re := by
  have h : (V * Vᴴ) i i = ((∑ j, Complex.normSq (V i j) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [conjTranspose_apply]
    exact Complex.mul_conj _
  rw [h,Complex.ofReal_re]
  refine le_trans ?_ (single_le_sum (f:=fun j => Complex.normSq (V i j))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  change (V i i).re^2 ≤ Complex.normSq (V i i)
  rw [Complex.normSq_apply,pow_two]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

variable [Fintype D] [DecidableEq D]

def pivot (U : Matrix D D ℂ) (M : Matrix D J ℂ) (i : D) : ℝ :=
  ((Uᴴ * leftRoot M * U) i i).re

theorem pivot_sum (U : Matrix D D ℂ) (hu : U * Uᴴ = 1) (M : Matrix D J ℂ) :
    ∑ i, pivot U M i = schmidtSum M := by
  have e : (Uᴴ * leftRoot M * U).trace = (leftRoot M).trace := by
    rw [trace_mul_cycle,hu,Matrix.one_mul]
  simpa only [trace,diag_apply,Complex.re_sum,pivot,schmidtSum] using congrArg Complex.re e

theorem pivot_control (U : Matrix D D ℂ) (hu : U * Uᴴ = 1) (M : Matrix D J ℂ) (i : D) :
    pivot U M i ^ 2 ≤ ((Uᴴ * (M * Mᴴ) * U) i i).re := by
  have h := diag_control (Uᴴ * leftRoot M * U) i
  rw [conjTranspose_mul,conjTranspose_mul,(leftRoot_psd M).1.eq,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ U Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc Uᴴ (leftRoot M) (leftRoot M),leftRoot_sq] at h
  exact h

variable [Fintype E] [Fintype F]

theorem schmidt_midpoint (M : Matrix D J ℂ) (N : Matrix D E ℂ) (T : Matrix D F ℂ)
    (h : M * Mᴴ + N * Nᴴ = T * Tᴴ + T * Tᴴ) :
    schmidtSum M + schmidtSum N ≤ 2 * schmidtSum T := by
  let H := posSemidef_self_mul_conjTranspose T
  let U : Matrix D D ℂ := H.1.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := unitary.coe_mul_star_self _
  have hu' : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have e : T * Tᴴ = U * diagonal (fun i => (coefficients T i : ℂ)) * Uᴴ :=
    H.1.spectral_theorem
  have d : Uᴴ * (T * Tᴴ) * U = diagonal (fun i => (coefficients T i : ℂ)) := by
    rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,hu',Matrix.one_mul,
      Matrix.mul_assoc,hu',Matrix.mul_one]
  have h' := congrArg (fun A : Matrix D D ℂ => Uᴴ * A * U) h
  simp only [Matrix.mul_add,Matrix.add_mul,d] at h'
  rw [← pivot_sum U hu M,← pivot_sum U hu N,← sum_add_distrib,schmidt_spectrum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hd := congrArg (fun A : Matrix D D ℂ => (A i i).re) h'
  simp only [Matrix.add_apply,Complex.add_re,diagonal_apply_eq,Complex.ofReal_re] at hd
  change pivot U M i + pivot U N i ≤ 2 * Real.sqrt (coefficients T i)
  have hs : (pivot U M i + pivot U N i)/2 ≤ Real.sqrt (coefficients T i) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [pivot_control U hu M i,pivot_control U hu N i,sq_nonneg (pivot U M i - pivot U N i)]
  linarith

end Monitoring
