import Monitoring.Row

open Finset
noncomputable section
namespace Monitoring

variable {C : Type*} {s : Finset C} {z q : ℝ}

/-- Discounts for horizontal bonds and for visited intervals, respectively. -/
structure Discounts (z q : ℝ) : Prop where
  z0 : 0 ≤ z
  z1 : z ≤ 1
  q0 : 0 ≤ q
  q1 : q ≤ 1

theorem Discounts.mono (h : Discounts z q) {l m d t : ℕ} (hd : d ≤ l) (ht : t ≤ m) :
    z ^ l * q ^ m ≤ z ^ d * q ^ t :=
  mul_le_mul (pow_le_pow_of_le_one h.z0 h.z1 hd)
    (pow_le_pow_of_le_one h.q0 h.q1 ht) (pow_nonneg h.q0 _) (pow_nonneg h.z0 _)

/-- The two kinds of components spend a single budget. We use the
    maximum of their discounts, which is also valid for no layers. -/
theorem Discounts.either (h : Discounts z q)
    {m l : C → ℕ} {d t : ℕ} {w B : C → ℝ}
    (w0 : ∀ c ∈ s, 0 ≤ w c)
    (mass : ∑ c ∈ s, w c ≤ 1)
    (pay : ∀ c ∈ s, B c ≤ w c * (z ^ l c * q ^ m c))
    (reach : ∀ c ∈ s, d ≤ l c ∨ t ≤ m c) :
    ∑ c ∈ s, B c ≤ max (z ^ d) (q ^ t) := by
  have step (c : C) (hc : c ∈ s) : z ^ l c * q ^ m c ≤ max (z ^ d) (q ^ t) := by
    rcases reach c hc with hd | ht
    · apply le_max_of_le_left
      simpa only [pow_zero, mul_one] using h.mono hd (Nat.zero_le (m c))
    · apply le_max_of_le_right
      simpa only [pow_zero, one_mul] using h.mono (Nat.zero_le (l c)) ht
  calc
    _ ≤ ∑ c ∈ s, w c * max (z ^ d) (q ^ t) :=
      sum_le_sum fun c hc =>
        (pay c hc).trans (mul_le_mul_of_nonneg_left (step c hc) (w0 c hc))
    _ = (∑ c ∈ s, w c) * max (z ^ d) (q ^ t) := (sum_mul _ _ _).symm
    _ ≤ 1 * max (z ^ d) (q ^ t) :=
      mul_le_mul_of_nonneg_right mass (le_max_of_le_left (pow_nonneg h.z0 _))
    _ = _ := one_mul _

/-- A version allowing either kind of component to be absent. -/
theorem Discounts.cap (h : Discounts z q)
    {m l : C → ℕ} {K : ℝ} {w B : C → ℝ}
    (hK : 0 ≤ K) (w0 : ∀ c ∈ s, 0 ≤ w c)
    (mass : ∑ c ∈ s, w c ≤ 1)
    (pay : ∀ c ∈ s, B c ≤ w c * (z ^ l c * q ^ m c))
    (reach : ∀ c ∈ s, (∃ d, d ≤ l c ∧ z ^ d ≤ K) ∨
                         (∃ t, t ≤ m c ∧ q ^ t ≤ K)) :
    ∑ c ∈ s, B c ≤ K := by
  have step (c : C) (hc : c ∈ s) : z ^ l c * q ^ m c ≤ K := by
    rcases reach c hc with ⟨d, hd, hz⟩ | ⟨t, ht, hq⟩
    · apply le_trans _ hz
      simpa only [pow_zero, mul_one] using h.mono hd (Nat.zero_le (m c))
    · apply le_trans _ hq
      simpa only [pow_zero, one_mul] using h.mono (Nat.zero_le (l c)) ht
  calc
    _ ≤ ∑ c ∈ s, w c * K := sum_le_sum fun c hc =>
      (pay c hc).trans (mul_le_mul_of_nonneg_left (step c hc) (w0 c hc))
    _ = (∑ c ∈ s, w c) * K := (sum_mul _ _ _).symm
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right mass hK
    _ = _ := one_mul _
end Monitoring
