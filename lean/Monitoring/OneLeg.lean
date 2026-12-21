import Monitoring.Flips
import Monitoring.Records

open MeasureTheory Finset
noncomputable section
namespace Monitoring
variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]

theorem orthogonal_pair {Q M : m → m → ℝ}
    (unit : ∀ a, ∑ b, (Q a b)^2 = 1) :
    (∑ a, ∑ b, Q a b * M a b) ≤ ∑ a, radius (M a) := by
  apply sum_le_sum
  intro a _
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq
  rw [unit, Real.sqrt_one, one_mul]
  rfl

/-- The rows encode the real part of Tr(w_a K w_b ρ K*). Both
    Majoranas of each mode give the same flip cost. -/
theorem toggle_pair (S : Modes ι) (Q M : m → m → ℝ)
    (unit : ∀ a, ∑ b, (Q a b)^2 = 1)
    (e : 2*S.flipSum = ∑ a, ∑ b, Q a b * M a b) :
    2 * max S.count (S.density * ∑ i, S.r i) ≤ ∑ a, radius (M a) := by
  have h := max_le S.count_bound S.ratio_bound
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
    (e.le.trans (orthogonal_pair unit))

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
  {L : ℕ} {T : ℝ}

/-- The analytic input is the one-leg integral bound for each auxiliary
    column. Normalization at records of zero density is avoided. -/
theorem one_leg (dim : Fintype.card m = 2*L)
    (S : Ω → Modes ι) (Q M : Ω → m → m → ℝ)
    (unit : ∀ᵐ ω ∂ξ, ∀ a, ∑ b, (Q ω a b)^2 = 1)
    (e : ∀ᵐ ω ∂ξ, 2*(S ω).flipSum = ∑ a, ∑ b, Q ω a b * M ω a b)
    (fin : ∀ a, Integrable (fun ω => radius (M ω a)) ξ)
    (amp : ∀ a, (∫ ω, radius (M ω a) ∂ξ) ≤ Real.sqrt (2*L) * T)
    (F : Ω → ℝ) (hf : Integrable F ξ)
    (target : ∀ᵐ ω ∂ξ, F ω ≤ max (S ω).count ((S ω).density * ∑ i, (S ω).r i)) :
    (∫ ω, F ω ∂ξ) ≤ (L : ℝ) * (Real.sqrt (2*L) * T) := by
  have h : ∀ᵐ ω ∂ξ, 2 * F ω ≤ ∑ a, radius (M ω a) := by
    filter_upwards [unit, e, target] with ω hw eq t
    exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans
      (toggle_pair (S ω) (Q ω) (M ω) hw eq)
  have im : ∀ a ∈ (univ : Finset m), Integrable (fun ω => radius (M ω a)) ξ :=
    fun a _ => fin a
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  calc
    _ = ∫ ω, 2 * F ω ∂ξ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, ∑ a, radius (M ω a) ∂ξ :=
      integral_mono_ae (hf.const_mul _) (integrable_finset_sum _ im) h
    _ = ∑ a, ∫ ω, radius (M ω a) ∂ξ := integral_finset_sum _ im
    _ ≤ ∑ _a : m, Real.sqrt (2*L) * T := sum_le_sum fun a _ => amp a
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, dim]; push_cast; ring
end Monitoring
