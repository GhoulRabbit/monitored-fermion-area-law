import Monitoring.ComponentCost
import Monitoring.Cut
import Monitoring.Records

noncomputable section
namespace Monitoring
open Finset MeasureTheory
variable {A : Finset ℕ} {L i : ℕ} {z q δ T : ℝ}
variable {C : Type*} {s : Finset C}

/-- The first alternative reaches an external physical site, while the
    second has enough time-discount to pay T (the initial interface).
    For product data the second alternative can be omitted and T = 0. -/
def Reaches (s : Finset C) (L : ℕ) (A : Finset ℕ) (i : ℕ)
    (l m : C → ℕ) (q T : ℝ) : Prop :=
  ∀ c ∈ s, (∃ j, j < L ∧ j ∉ A ∧ Nat.dist i j ≤ l c) ∨ q ^ m c ≤ T

theorem Discounts.profile_cap (h : Discounts z q)
    (hi : i ∈ A) (hi' : i < L) (hT : 0 ≤ T) (hd : 0 < δ)
    {m l : C → ℕ} {w B : C → ℝ}
    (w0 : ∀ c ∈ s, 0 ≤ w c) (mass : ∑ c ∈ s, w c ≤ 1)
    (pay : ∀ c ∈ s, B c ≤ w c * (z ^ l c * q ^ m c))
    (reach : Reaches s L A i l m q T) :
    ∑ c ∈ s, B c ≤ (max (profile L A (z ^ δ) i) (T ^ δ)) ^ δ⁻¹ := by
  have hz := Real.rpow_nonneg h.z0 δ
  have pk : 0 ≤ max (profile L A (z ^ δ) i) (T ^ δ) :=
    le_max_of_le_right (Real.rpow_nonneg hT _)
  have hk := Real.rpow_nonneg pk δ⁻¹
  refine h.cap hk w0 mass pay ?_
  intro c hc
  rcases reach c hc with ⟨j, hj, hj', d⟩ | t
  · left
    refine ⟨Nat.dist i j, d, ?_⟩
    rw [← Real.rpow_le_rpow_iff (pow_nonneg h.z0 _) hk hd,
      Real.rpow_inv_rpow pk hd.ne', ← Real.rpow_natCast_mul h.z0, mul_comm _ δ,
      Real.rpow_mul_natCast h.z0]
    exact le_max_of_le_left (price_of_distance hz (Real.rpow_le_one h.z0 h.z1 hd.le)
      hi hi' hj' hj)
  · right
    refine ⟨m c, le_rfl, t.trans ?_⟩
    rw [← Real.rpow_le_rpow_iff hT hk hd, Real.rpow_inv_rpow pk hd.ne']
    exact le_max_right _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Discounts.power_cap (h : Discounts z q)
    (hi : i ∈ A) (hi' : i < L) (hT : 0 ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1)
    {m l : C → ℕ} {w B : C → ℝ} {F : Ω → ℝ}
    (w0 : ∀ c ∈ s, 0 ≤ w c) (mass : ∑ c ∈ s, w c ≤ 1)
    (pay : ∀ c ∈ s, B c ≤ w c * (z ^ l c * q ^ m c))
    (reach : Reaches s L A i l m q T)
    (hf : ∀ᵐ ω ∂P, 0 ≤ F ω) (hint : Integrable F P)
    (hp : Integrable (fun ω => F ω ^ δ) P)
    (avg : (∫ ω, F ω ∂P) ≤ ∑ c ∈ s, B c) :
    (∫ ω, F ω ^ δ ∂P) ≤ max (profile L A (z ^ δ) i) (T ^ δ) := by
  have pk : 0 ≤ max (profile L A (z ^ δ) i) (T ^ δ) :=
    le_max_of_le_right (Real.rpow_nonneg hT _)
  have b := h.profile_cap hi hi' hT hd w0 mass pay reach
  exact (average_power hd.le hd' hf hint hp (avg.trans b)).trans_eq
    (Real.rpow_inv_rpow pk hd.ne')
end Monitoring
