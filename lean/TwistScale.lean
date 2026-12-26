import TwistIntegral
noncomputable section
namespace Monitoring.Twist
open Real

theorem scale_bound {θ r : ℝ} (hr : 0 < r) (he : exp (-(2*θ)) = r^3) :
    1 / (√(cosh (4*θ)) * r^2) ≤ 2*r := by
  have hc := cosh_pos (4*θ)
  have h : exp (2*θ) ≤ 2 * √(cosh (4*θ)) := by
    have hs := Real.sq_sqrt hc.le
    have hh : exp (2*θ)^2 = exp (4*θ) := by rw [sq, ← exp_add]; congr 1; ring
    have hh' := Real.cosh_eq (4*θ)
    nlinarith [exp_pos (-(4*θ)), exp_pos (4*θ), sqrt_nonneg (cosh (4*θ))]
  apply (div_le_iff₀ (by positivity : 0 < √(cosh (4*θ)) * r^2)).mpr
  calc
    1 = exp (2*θ) * r^3 := by rw [← he, ← exp_add, add_neg_cancel, exp_zero]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hr.le 3)]

theorem exp_bound (k : ℕ) {r b : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hb : 0 ≤ b) (he : b ≤ 2*r) :
    (1+b)^k * ((1+r)^(2*k) * exp (2*k*r^3)) ≤ exp (6*k*r) := by
  have u (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (1+x)^n ≤ exp (n*x) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _
  refine (mul_le_mul (u b hb k) (mul_le_mul_of_nonneg_right (u r hr.le (2*k))
    (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  push_cast
  have h3 : r^3 ≤ r := by simpa using pow_le_pow_of_le_one hr.le hu (show 1 ≤ 3 by decide)
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)]

open Matrix Finset Frame Clip Sector MeasureTheory
variable {k : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J] [Fintype J]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) J ℂ} {l : List (Fin k)} {θ r : ℝ}

theorem occupation_exp (hk : entrywise K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hl : l.Nodup) (hu : l.toFinset = univ)
    (hp : fixedBound ξ K X l θ (exp (2*k*r^3)))
    (hn : fixedBound ξ K X l (-θ) (exp (2*k*r^3)))
    (hr : 0 < r) (hr1 : r ≤ 1) (he : exp (-(2*θ)) = r^3) :
    let P := bornMeasure ξ (fun ω => K ω * X)
    Integrable (fun ω => gen (t ω).1 (K ω * X) r⁻¹) P ∧
    (∫ ω, gen (t ω).1 (K ω * X) r⁻¹ ∂P) ≤ exp (6*k*r) := by
  have hc := cosh_pos (4*θ)
  have hb : 0 ≤ 1 / (√(cosh (4*θ)) * r^2) := by positivity
  have h := gen_integral hk ht eq hl hu hp hn hr.le hb
  dsimp only at h
  have hx : 1 / (√(cosh (4*θ)) * r^2) * r * √(cosh (4*θ)) = r⁻¹ := by
    have h0 := Real.sqrt_pos.mpr hc
    field_simp
    ring
  rw [hx] at h
  exact ⟨h.1, h.2.trans (exp_bound k hr hr1 hb (scale_bound hr he))⟩

end Monitoring.Twist
