import Monitoring.Exchange
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! The Born factor in the order-one-half entropy, including records of weight zero. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J]

def probabilityWeight (M : Matrix D J ℂ) : ℝ := (M * Mᴴ).trace.re

variable [DecidableEq D]

def coefficients (M : Matrix D J ℂ) (i : D) :=
  (posSemidef_self_mul_conjTranspose M).1.eigenvalues i

theorem coefficients_nn (M : Matrix D J ℂ) (i : D) : 0 ≤ coefficients M i :=
  (posSemidef_self_mul_conjTranspose M).eigenvalues_nonneg i

theorem weight_sum (M : Matrix D J ℂ) : probabilityWeight M = ∑ i, coefficients M i := by
  let h := posSemidef_self_mul_conjTranspose M
  let U : Matrix D D ℂ := h.1.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have e : M * Mᴴ = U * diagonal (fun i => (coefficients M i : ℂ)) * Uᴴ :=
    h.1.spectral_theorem
  unfold probabilityWeight
  rw [e,trace_mul_cycle,hu,Matrix.one_mul,trace_diagonal,← Complex.ofReal_sum]
  rfl

omit [DecidableEq D] in
theorem weight_nn (M : Matrix D J ℂ) : 0 ≤ probabilityWeight M :=
  (Complex.nonneg_iff.mp (positive_trace (posSemidef_self_mul_conjTranspose M))).1

theorem schmidt_zero (M : Matrix D J ℂ) :
    schmidtSum M = 0 ↔ probabilityWeight M = 0 := by
  rw [schmidt_spectrum,weight_sum]
  change (∑ i, Real.sqrt (coefficients M i)) = 0 ↔ _
  rw [sum_eq_zero_iff_of_nonneg
    (fun i _ => Real.sqrt_nonneg (coefficients M i)),sum_eq_zero_iff_of_nonneg
    (fun i _ => coefficients_nn M i)]
  exact forall_congr' fun i => forall_congr' fun _ =>
    Real.sqrt_eq_zero (coefficients_nn M i)

def recordHalf (M : Matrix D J ℂ) : ℝ :=
  2 * Real.log (∑ i, Real.sqrt (coefficients M i / probabilityWeight M))

theorem record_spectrum (M : Matrix D J ℂ) :
    recordHalf M = 2 * Real.log (schmidtSum M / Real.sqrt (probabilityWeight M)) := by
  unfold recordHalf
  rw [schmidt_spectrum,Finset.sum_div]
  have e (i : D) : Real.sqrt (coefficients M i / probabilityWeight M) =
      Real.sqrt (coefficients M i) / Real.sqrt (probabilityWeight M) :=
    Real.sqrt_div (coefficients_nn M i) _
  simp_rw [e]
  rfl

theorem half_weight (M : Matrix D J ℂ) :
    probabilityWeight M * Real.exp (recordHalf M) = (schmidtSum M)^2 := by
  by_cases h : probabilityWeight M = 0
  · rw [h,zero_mul,(schmidt_zero M).mpr h]
    norm_num
  have hp := (weight_nn M).lt_of_ne (Ne.symm h)
  have hs := (schmidt_nonneg M).lt_of_ne (Ne.symm (mt (schmidt_zero M).mp h))
  have he : 0 < schmidtSum M / Real.sqrt (probabilityWeight M) := by positivity
  rw [record_spectrum,two_mul,Real.exp_add,Real.exp_log he,← pow_two,div_pow,
    Real.sq_sqrt hp.le,mul_div_cancel₀ _ h]

variable [DecidableEq J]

theorem record_swap (p : D → Bool) (q : J → Bool) (M : Matrix D J ℂ) :
    probabilityWeight M * Real.exp (recordHalf M) = schmidtSum (rotated p q M) := by
  rw [half_weight,rotation_schmidt]

end Monitoring
