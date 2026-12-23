import Monitoring.HistoryMoment

/-! Measurable power sums without a measurable choice of singular vectors. -/
noncomputable section
namespace Monitoring
open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {D J Ω : Type*} [Fintype D] [Fintype J] [DecidableEq D] [MeasurableSpace Ω]

private theorem sandwich_power (U T : Matrix D D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (n : ℕ) : (U * T * Uᴴ)^n = U * T^n * Uᴴ := by
  induction n with
  | zero => simp only [pow_zero,Matrix.mul_one,hv]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ,Matrix.mul_assoc (U * T ^ n) Uᴴ,
      ← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc U]

theorem gram_trace_power (M : Matrix D J ℂ) (n : ℕ) :
    ((M * Mᴴ)^n).trace.re = ∑ i, (coefficients M i)^n := by
  let h := posSemidef_self_mul_conjTranspose M
  let U : Matrix D D ℂ := h.1.eigenvectorUnitary
  let d : D → ℂ := fun i => coefficients M i
  have hu : Uᴴ * U = 1 := unitary.coe_star_mul_self _
  have hv : U * Uᴴ = 1 := unitary.coe_mul_star_self _
  have e : M * Mᴴ = U * diagonal d * Uᴴ := h.1.spectral_theorem
  have ep : (M * Mᴴ)^n = U * (diagonal d)^n * Uᴴ := by
    rw [e,sandwich_power U _ hu hv]
  rw [ep,trace_mul_cycle,hu,Matrix.one_mul,diagonal_pow,trace_diagonal]
  simp only [Pi.pow_apply,d,← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.ofReal_re]

theorem entrywise.power {K : Ω → Matrix D D ℂ} (hk : entrywise K) (n : ℕ) :
    entrywise (fun ω => K ω ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact constant_entries _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.product hk

/-- Probability-zero records give the zero vector. In degree zero each
coordinate still contributes one, by the convention x^0 = 1. -/
theorem measurable_moment {M : Ω → Matrix D J ℂ} (hm : entrywise M) (n : ℕ) :
    Measurable (fun ω => ∑ i, (coefficients (M ω) i / probabilityWeight (M ω))^n) := by
  have he := (hm.product hm.adjoint).power n
  have ht : Measurable (fun ω => (((M ω * (M ω)ᴴ)^n).trace).re) := by
    apply Complex.continuous_re.measurable.comp
    simp only [Matrix.trace,diag_apply]
    exact Finset.measurable_sum _ fun i _ => he i i
  simp only [div_pow,← sum_div,← gram_trace_power]
  exact ht.div ((measurable_weight hm).pow_const _)

end Monitoring
