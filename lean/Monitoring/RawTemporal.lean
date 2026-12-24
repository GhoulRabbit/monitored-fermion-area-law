import Monitoring.RawLeg
import Monitoring.RawBook

/-! Only an initial component can contribute to a single odd leg.
The time discount then bounds the full amplified observable. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω C : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {b T H : ℝ}

variable {F : Type*} [Fintype F] {z q : ℝ} {K : Ω → Mat k}

def temporal (C F : Type*) [Fintype F] (ξ : Measure Ω)
    (K : Ω → Mat k) (z q T : ℝ) : Prop :=
  ∀ a (Y : Auxiliary k), ∃ A : Family C F (Occ k × Mode k) ξ z q (schmidtSum Y),
    legExpansion ξ K a Y A.terms A.output ∧ ∀ c ∈ A.terms, q ^ A.visits c ≤ T

variable [Inhabited F]

theorem temporal.bound (h : temporal C F ξ K z q T)
    (hk : entrywise K) (hd : Discounts z q) (ht : 0 ≤ T) :
    amplified ξ K T := by
  intro a Y
  obtain ⟨A,he,hc⟩ := h a Y
  have hs := mean_leg hk he A.finite
  exact ⟨hs.1,hs.2.trans (A.cap hd (schmidt_nonneg _) ht fun c hc' => Or.inr (hc c hc'))⟩

end Monitoring.Components
