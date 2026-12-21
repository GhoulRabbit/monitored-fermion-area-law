import Monitoring.CompressionTest
import Monitoring.Transport

open Real Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {ι m Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
  [MeasurableSpace Ω] {ξ P : Measure Ω} {c r : ℝ} {L : ℕ}

/-- The weaker estimate c r^3 ≥ 1/2 suffices for the constants. -/
theorem boost_constant (hr : 0 < r) (small : r ≤ 1) (hc : 0 < c)
    (scale : 1/2 ≤ c*r^3) (L : ℕ) :
    (1+1/(c*r^2))^L * ((1+r)^(2*L) * exp (2*L*r^3)) ≤ exp (6*L*r) := by
  have z : 1/(c*r^2) ≤ 2*r := by
    apply (div_le_iff₀ (by positivity : 0 < c*r^2)).mpr
    nlinarith
  have cube : r^3 ≤ r := pow_le_of_le_one hr.le small (by decide)
  have a : 1+1/(c*r^2) ≤ exp (2*r) :=
    le_trans (by linarith : 1+1/(c*r^2) ≤ 2*r+1) (add_one_le_exp _)
  have d : 1+r ≤ exp r := by linarith [Real.add_one_le_exp r]
  calc
    _ ≤ exp (2*r)^L * (exp r^(2*L) * exp (2*L*r^3)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) a L)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d _) (exp_pos _).le)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      push_cast
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left cube (Nat.cast_nonneg (α:=ℝ) L)]

theorem integrate_words (Y : Ω → Finset m → ℝ)
    (B : ℝ) (hr : 0 < r) (fin : ∀ I, Integrable (fun ω => Y ω I) ξ)
    (upper : ∀ I, (∫ ω, Y ω I ∂ξ) ≤ B) :
    Integrable (fun ω => tilted (Y ω) r) ξ ∧
    (∫ ω, tilted (Y ω) r ∂ξ) ≤ (1+r)^Fintype.card m * B := by
  have every : ∀ I ∈ (univ : Finset (Finset m)),
      Integrable (fun ω => Y ω I * r^I.card) ξ := fun I _ => (fin I).mul_const _
  constructor
  · exact integrable_finset_sum _ every
  · rw [← tilt_uniform m]
    unfold tilted
    rw [integral_finset_sum _ every, sum_mul]
    apply sum_le_sum
    intro I _
    rw [integral_mul_const, one_mul, mul_comm (r^I.card)]
    exact mul_le_mul_of_nonneg_right (upper _) (by positivity)

/-- From both signs of the transported two-copy test on each fixed word
    to exponential moments of the output occupation probabilities.
    d is the exact Born weight, p the conditional occupation law. -/
theorem occupation_moment
    (dim : Fintype.card ι = L) (dim' : Fintype.card m = 2*L)
    (hr : 0 < r) (small : r ≤ 1) (hc : 0 < c) (scale : 1/2 ≤ c*r^3)
    (Y : Ω → Finset m → ℝ) (d : Ω → ℝ) (p : Ω → Finset ι → ℝ)
    (nonneg : ∀ᵐ ω ∂ξ, ∀ I, 0 ≤ Y ω I)
    (fin : ∀ I, Integrable (fun ω => Y ω I) ξ)
    (upper : ∀ I, (∫ ω, Y ω I ∂ξ) ≤ exp (2*L*r^3))
    (test : ∀ᵐ ω ∂ξ, ∀ J, d ω * contained (p ω) J * c^J.card ≤
      ∑ I : Finset m with I.card = J.card, Y ω I)
    (weighted : Integrable (fun ω => d ω * tilted (p ω) (1+r⁻¹)) ξ)
    (born : (∫ ω, tilted (p ω) (1+r⁻¹) ∂P) =
      ∫ ω, d ω * tilted (p ω) (1+r⁻¹) ∂ξ) :
    (∫ ω, tilted (p ω) (1+r⁻¹) ∂P) ≤ exp (6*L*r) := by
  obtain ⟨ok, bd⟩ := integrate_words Y _ hr fin upper
  rw [dim'] at bd
  rw [born]
  calc
    _ ≤ ∫ ω, (1+1/(c*r^2))^Fintype.card ι * tilted (Y ω) r ∂ξ := by
      apply integral_mono_ae weighted (ok.const_mul _)
      filter_upwards [nonneg, test] with ω h t
      exact compare_vectors hr hc h t
    _ ≤ _ := by
      rw [integral_const_mul, dim]
      exact (mul_le_mul_of_nonneg_left bd (by positivity)).trans (boost_constant hr small hc scale L)

end Monitoring
