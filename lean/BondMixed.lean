import BondDifference
import Prices

/-! Iteration over distinct bonds. Only one-coordinate sections need to
have an analytic representative. The null set may vary with the section. -/
noncomputable section
namespace Monitoring.Bond
open MeasureTheory Metric Function
variable {D Ω I : Type*} [DecidableEq I] [MeasurableSpace Ω] {ξ : Measure Ω}
    {F : (I → ℂ) → Ω → Operator D} {R M : ℝ}

def edge (i : I) (F : (I → ℂ) → Ω → Operator D) (x : I → ℂ) (ω : Ω) :=
  F (update x i 1) ω - F (update x i 0) ω

def mixed : List I → ((I → ℂ) → Ω → Operator D) → (I → ℂ) → Ω → Operator D
  | [], F => F
  | i::l, F => mixed l (edge i F)

def regular (ξ : Measure Ω) (R : ℝ) (l : List I) (F : (I → ℂ) → Ω → Operator D) :=
  ∀ i ∈ l, ∀ x : I → ℂ,
    entrywise (fun p : ℂ × Ω => F (update x i p.1) p.2) ∧
    ∀ᵐ ω ∂ξ, ∀ a b, DifferentiableOn ℂ (fun z => F (update x i z) ω a b) (closedBall 0 R)

theorem regular.tail {i : I} {l : List I} (h : regular ξ R (i::l) F) (hi : i ∉ l) :
    regular ξ R l (edge i F) := by
  intro j hj x
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  have h1 := h j (List.mem_cons_of_mem _ hj) (update x i 1)
  have h0 := h j (List.mem_cons_of_mem _ hj) (update x i 0)
  simp only [edge,update_comm hji,Matrix.sub_apply]
  constructor
  · exact fun a b => (h1.1 a b).sub (h0.1 a b)
  filter_upwards [h1.2,h0.2] with ω h₁ h₀
  exact fun a b => (h₁ a b).sub (h₀ a b)

variable [SFinite ξ] [Fintype D] [DecidableEq D]

theorem mixed_price (l : List I) (x : I → ℂ) (hr : 1 < R) (hl : l.Nodup)
    (h : regular ξ R l F)
    (hb : ∀ y : I → ℂ, (∀ i ∈ l, ‖y i‖ = R) → (∀ i ∉ l, y i = x i) →
      recordPrice ξ (F y) M) :
    recordPrice ξ (mixed l F x) (M / (R-1)^l.length) := by
  induction l generalizing F M with
  | nil =>
    simpa only [mixed,List.length_nil,pow_zero,div_one] using hb x (by simp) (by simp)
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [mixed,List.length_cons,pow_succ',← div_div]
    apply ih hl.2 (h.tail hl.1)
    intro y hy he
    obtain ⟨hm,hf⟩ := h i List.mem_cons_self y
    apply difference_price (F:=fun z => F (update y i z)) hr hm hf
    intro z hz
    apply hb
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · simpa only [update_self] using hz
      · have hji : j ≠ i := fun h => hl.1 (h ▸ hj)
        rw [update_of_ne hji]
        exact hy j hj
    · intro j hj
      rw [List.mem_cons,not_or] at hj
      rw [update_of_ne hj.1,he _ hj.2]

end Monitoring.Bond
