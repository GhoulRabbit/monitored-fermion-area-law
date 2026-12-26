import TwistLayers

/-! A tree budget at each final site bounds the sum of the marked costs.
Zero width is handled by the vanished mark, without a positive-width
assumption or an auxiliary component in the exploration code. -/
noncomputable section
namespace Monitoring.Twist
open Finset Real MeasureTheory

structure Columns {C : Type*} (k M : ℕ) (B F : Type*) [Fintype F] (s : Finset C) where
  visit : C → Visits k M B
  P : C → ℝ
  nonneg : ∀ c ∈ s, 0 ≤ P c
  source : C → ℕ
  hit : ∀ c ∈ s, source c ∈ range k
  roots : ∀ i ∈ range k, Rooted F (s.filter (fun c => source c = i)) P 1

namespace Columns
variable {k M : ℕ} {C B F Ω : Type*} [Fintype F] {s : Finset C}
    {u a b θ : ℝ} (D : Columns k M B F s)

def price (θ a b : ℝ) (c : C) := (D.visit c).charge θ a b (D.P c)

theorem price_nonneg (θ a b : ℝ) (c : C) (hc : c ∈ s) : 0 ≤ D.price θ a b c :=
  (D.visit c).charge_nonneg (D.nonneg c hc) θ a b

variable [Inhabited F]

theorem total (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b) (ht : |θ| = M*u/4) :
    ∑ c ∈ s, D.price θ a b c ≤ 2*k*exp (-(M:ℝ)*u/6)^3 := by
  have h : ∑ c ∈ s, D.P c ≤ (k:ℝ) := by
    simpa only [card_range,mul_one] using sum_per_source (range k) D.source D.hit
      (fun i hi => (D.roots i hi).bound)
  calc
    _ ≤ ∑ c ∈ s, 2 * exp (-(M:ℝ)*u/2) * D.P c :=
      sum_le_sum fun c hc => (D.visit c).charge_bound hu ha hb ht (D.nonneg c hc)
    _ ≤ 2 * exp (-(M:ℝ)*u/2) * k := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, show ↑(3:ℕ)*(-(M:ℝ)*u/6) = -(M:ℝ)*u/2 by ring]
      ring

theorem integral [MeasurableSpace Ω] {ξ : Measure Ω} {T : Ω → ℝ}
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b) (ht : |θ| = M*u/4)
    (m : Marks s (D.price θ a b) ξ T) :
    Integrable T ξ ∧ (∫ ω, T ω ∂ξ) ≤ exp (2*k*exp (-(M:ℝ)*u/6)^3) :=
  ⟨m.fin,m.estimate (D.price_nonneg θ a b) (D.total hu ha hb ht)⟩

end Columns
end Monitoring.Twist
