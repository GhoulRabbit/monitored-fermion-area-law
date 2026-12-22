import Monitoring.Polar
import Mathlib.Data.Matrix.Kronecker
/-! The sum of Schmidt coefficients, its transpose symmetry and multiplicativity. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder Kronecker
variable {D J E F : Type*}

theorem adj_tensor (M : Matrix D J ℂ) (N : Matrix E F ℂ) :
    (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [kronecker_apply,mul_comm]

theorem adj_transpose (M : Matrix D J ℂ) : (Mᵀ)ᴴ = (Mᴴ)ᵀ := by
  ext i j
  rfl

variable [Fintype D] [Fintype J] [Fintype E] [Fintype F]

theorem positive_tensor {M : Matrix D D ℂ} {N : Matrix E E ℂ}
    (hm : M.PosSemidef) (hn : N.PosSemidef) : (M ⊗ₖ N).PosSemidef := by
  obtain ⟨X,hX⟩ := posSemidef_iff_eq_transpose_mul_self.mp hm
  obtain ⟨Y,hY⟩ := posSemidef_iff_eq_transpose_mul_self.mp hn
  rw [hX,hY,mul_kronecker_mul,← adj_tensor]
  exact posSemidef_conjTranspose_mul_self _

theorem positive_trace {M : Matrix D D ℂ} (hm : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  apply sum_nonneg
  intro i _
  let a : D → ℂ := Pi.single i 1
  have h : star a = a := by
    funext j
    by_cases he : j = i <;> simp [Pi.single_apply,he,a]
  have h' := hm.2 a
  rw [h] at h'
  simpa [a] using h'

variable [DecidableEq D]

def schmidtSum (M : Matrix D J ℂ) := (leftRoot M).trace.re

theorem schmidt_nonneg (M : Matrix D J ℂ) : 0 ≤ schmidtSum M :=
  (Complex.nonneg_iff.mp (positive_trace (leftRoot_psd M))).1

theorem schmidt_trace (M : Matrix D J ℂ) : (leftRoot M).trace = (schmidtSum M : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (positive_trace (leftRoot_psd M))).2.symm

theorem schmidt_spectrum (M : Matrix D J ℂ) :
    schmidtSum M =
      ∑ i, Real.sqrt ((posSemidef_self_mul_conjTranspose M).1.eigenvalues i) := by
  apply Complex.ofReal_injective
  rw [← schmidt_trace,Complex.ofReal_sum]
  let h := posSemidef_self_mul_conjTranspose M
  let U : Matrix D D ℂ := h.1.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  change (U * diagonal (fun i => ((Real.sqrt (h.1.eigenvalues i) : ℝ) : ℂ)) * Uᴴ).trace = _
  rw [trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal]

variable [DecidableEq E]

theorem leftRoot_tensor (M : Matrix D J ℂ) (N : Matrix E F ℂ) :
    leftRoot (M ⊗ₖ N) = leftRoot M ⊗ₖ leftRoot N := by
  symm
  apply (positive_tensor (leftRoot_psd M) (leftRoot_psd N)).eq_sqrt_of_sq_eq
    (posSemidef_self_mul_conjTranspose _)
  rw [pow_two,← mul_kronecker_mul,leftRoot_sq,leftRoot_sq,adj_tensor,mul_kronecker_mul]

theorem schmidt_tensor (M : Matrix D J ℂ) (N : Matrix E F ℂ) :
    schmidtSum (M ⊗ₖ N) = schmidtSum M * schmidtSum N := by
  apply Complex.ofReal_injective
  rw [← schmidt_trace,Complex.ofReal_mul,← schmidt_trace,← schmidt_trace,
      leftRoot_tensor,trace_kronecker]

variable [DecidableEq J]

theorem schmidt_transpose (M : Matrix D J ℂ) : schmidtSum Mᵀ = schmidtSum M := by
  have h := posSemidef_conjTranspose_mul_self M
  have he : h.sqrtᵀ = leftRoot Mᵀ := by
    apply h.posSemidef_sqrt.transpose.eq_sqrt_of_sq_eq (posSemidef_self_mul_conjTranspose _)
    rw [pow_two,← transpose_mul,h.sqrt_mul_self,transpose_mul,adj_transpose]
  unfold schmidtSum
  rw [← he,trace_transpose,trace_root_other]

end Monitoring
