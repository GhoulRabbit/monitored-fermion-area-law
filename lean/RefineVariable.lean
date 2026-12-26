import RefineScalar

/-! # Joint time-varying operator bounds survive averaging of each independent channel. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
open scoped ComplexConjugate
variable {F G : ℝ → Mat k} {f g : ℝ → ℂ} {B : ℝ} {I : Type*}
variable {b c : ℝ → ℝ}

theorem mean_control (hi : locInt F) (hb : ∀ t, normCap (F t) (b t))
    (hbi : ∀ u v, IntervalIntegrable b volume u v) (u v : ℝ) :
    normCap (mean F u v) (avg b u v) := by
  refine ⟨avg_nonneg (fun t => (hb t).1) u v,fun x => ?_⟩
  let y := mean F u v *ᵥ x
  let r := Real.sqrt (squareMass y * squareMass x)
  have hr : r^2 = squareMass y * squareMass x :=
    Real.sq_sqrt (mul_nonneg (mass_zero_le _) (mass_zero_le _))
  have h (t : ℝ) : ‖star y ⬝ᵥ (F t *ᵥ x)‖ ≤ b t * r := by
    apply le_of_sq_le_sq _ (mul_nonneg (hb t).1 (Real.sqrt_nonneg _))
    rw [mul_pow,hr]
    refine (norm_pair_sq _ _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hb t).2 x) (mass_zero_le y)
  have he := cavg_le_avg (b:=fun t => b t * r)
    (fun a d => (hbi a d).mul_const _) h u v
  rw [cavg_pair hi,avg_mul_const] at he
  change ‖star y ⬝ᵥ y‖ ≤ _ at he
  rw [star_self_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_zero_le _)] at he
  have hn := pow_le_pow_left₀ (mass_zero_le _) he 2
  rw [mul_pow,hr,mul_left_comm,pow_two] at hn
  rcases (mass_zero_le y).eq_or_lt with hy|hy
  · change squareMass y ≤ _
    rw [← hy]
    exact mul_nonneg (sq_nonneg _) (mass_zero_le _)
  exact le_of_mul_le_mul_left hn hy

theorem avg_sq_sum {z : I → ℝ → ℝ} (s : Finset I)
    (hi : ∀ i ∈ s, ∀ u v, IntervalIntegrable (z i) volume u v)
    (h2i : ∀ i ∈ s, ∀ u v, IntervalIntegrable (fun t => z i t ^ 2) volume u v)
    (hc : ∀ t, ∑ i ∈ s, z i t ^ 2 ≤ B) (u v : ℝ) :
    ∑ i ∈ s, avg (z i) u v ^ 2 ≤ B := by
  refine (sum_le_sum fun i h => avg_sq (hi i h) (h2i i h) u v).trans ?_
  rw [← avg_sum (z:=fun i t => z i t ^ 2) s h2i]
  apply le_trans (le_abs_self _)
  exact avg_bound (fun t => by
    rw [abs_of_nonneg (sum_nonneg fun i _ => sq_nonneg _)]
    exact hc t) u v


end Monitoring.Refine
