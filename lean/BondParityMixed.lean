import BondParityPrice
import BondMixed

/-! Hold the parity on every selected edge fixed while integrating
the remaining coordinates. A sign set contains exactly the odd edges. -/
noncomputable section
namespace Monitoring.Bond
open MeasureTheory Metric Function Finset
variable {D Ω I : Type*} [DecidableEq I] [MeasurableSpace Ω] {ξ : Measure Ω}
    {F : (I → ℂ) → Ω → Operator D} {R M : ℝ}

def markedEdge (i : I) (b : Bool) (F : (I → ℂ) → Ω → Operator D) (x : I → ℂ)
    (ω : Ω) : Operator D := parityBond b (fun z => F (update x i z) ω)

def byParity (s : Finset I) : List I → ((I → ℂ) → Ω → Operator D) →
    (I → ℂ) → Ω → Operator D
  | [], F => F
  | i::l, F => byParity s l (markedEdge i (decide (i ∈ s)) F)

def profile (s t : Finset I) (R : ℝ) := ∏ i ∈ t, oddRate (decide (i ∈ s)) R

theorem regular.atParity {i : I} {l : List I} (h : regular ξ R (i::l) F)
    (hi : i ∉ l) (b : Bool) : regular ξ R l (markedEdge i b F) := by
  intro j hj x
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  have h1 := h j (List.mem_cons_of_mem _ hj) (update x i 1)
  have h0 := h j (List.mem_cons_of_mem _ hj) (update x i 0)
  have hn := h j (List.mem_cons_of_mem _ hj) (update x i (-1))
  simp only [markedEdge,parityBond,update_comm hji,Matrix.smul_apply,Matrix.add_apply,
    Matrix.sub_apply,smul_eq_mul]
  constructor
  · exact fun a c => measurable_const.mul (((h1.1 a c).sub (h0.1 a c)).add
      (measurable_const.mul ((hn.1 a c).sub (h0.1 a c))))
  filter_upwards [h1.2,h0.2,hn.2] with ω h₁ h₀ hn'
  exact fun a c => (((h₁ a c).sub (h₀ a c)).add
    (((hn' a c).sub (h₀ a c)).const_mul _)).const_mul _

variable [SFinite ξ] [Fintype D] [DecidableEq D]

theorem parity_mixed (s : Finset I) (l : List I) (x : I → ℂ) (hr : 1 < R)
    (hl : l.Nodup) (h : regular ξ R l F)
    (hb : ∀ y : I → ℂ, (∀ i ∈ l, ‖y i‖ = R) → (∀ i ∉ l, y i = x i) →
      recordPrice ξ (F y) M) :
    recordPrice ξ (byParity s l F x) (profile s l.toFinset R * M) := by
  induction l generalizing F M with
  | nil =>
    simpa only [byParity,profile,List.toFinset_nil,prod_empty,one_mul] using
      hb x (by simp) (by simp)
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have he : profile s (i::l).toFinset R * M =
        profile s l.toFinset R * (oddRate (decide (i ∈ s)) R * M) := by
      rw [profile,profile,List.toFinset_cons,prod_insert (by simpa using hl.1)]
      ring
    rw [byParity,he]
    apply ih hl.2 (h.atParity hl.1 _)
    intro y hy h0
    obtain ⟨hm,hf⟩ := h i List.mem_cons_self y
    apply parity_price (F:=fun z => F (update y i z)) _ hr hm hf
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
      rw [update_of_ne hj.1,h0 _ hj.2]

end Monitoring.Bond