import BondParityBlock
import BondParitySum
import BondPass

/-! The parity split uses the real ternary grid. The passage from split
words to the record limit does not require convergence on a complex
circle, or even a definition of the continuous process there. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Function
open scoped ComplexConjugate
variable {I D Ω : Type*} [DecidableEq I] {l : List I}

open scoped Classical in
def switches : List I → Finset (I → ℂ)
  | [] => {0}
  | i::l => (switches l).biUnion (fun y => {update y i 0,update y i 1,update y i (-1)})

theorem switches_update {y : I → ℂ} (hy : y ∈ switches l) (i : I) {z : ℂ}
    (hz : z = 0 ∨ z = 1 ∨ z = -1) : update y i z ∈ switches (i::l) := by
  classical
  rw [switches]
  refine mem_biUnion.mpr ⟨y,hy,?_⟩
  rcases hz with rfl|rfl|rfl <;> simp

theorem mirror_switches {y : I → ℂ} (hy : y ∈ switches l) : mirror y = y := by
  classical
  induction l generalizing y with
  | nil =>
    rw [switches,mem_singleton] at hy
    subst y
    ext i
    simp [mirror]
  | cons i l ih =>
    rw [switches] at hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp [mirror_update,ih hx]

variable {F : (I → ℂ) → Ω → Operator D} {B : ℕ → (I → ℂ) → Ω → Operator D}

theorem parity_entries [MeasurableSpace Ω] (s : Finset I)
    (h : ∀ y ∈ switches l, entrywise (F y)) : entrywise (byParity s l F 0) := by
  induction l generalizing F with
  | nil => exact h 0 (by simp [switches])
  | cons i l ih =>
    rw [byParity]
    apply ih
    intro y hy a b
    simp only [markedEdge,parityBond,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    have h₀ := h _ (switches_update hy i (z:=0) (by simp)) a b
    have h₁ := h _ (switches_update hy i (z:=1) (by simp)) a b
    have hn := h _ (switches_update hy i (z:=-1) (by simp)) a b
    exact measurable_const.mul ((h₁.sub h₀).add (measurable_const.mul (hn.sub h₀)))

theorem parity_limit (s : Finset I) {ω : Ω}
    (h : ∀ y ∈ switches l, ∀ a b,
      Tendsto (fun n => B n y ω a b) atTop (𝓝 (F y ω a b))) (a b : D) :
    Tendsto (fun n => byParity s l (B n) 0 ω a b) atTop (𝓝 (byParity s l F 0 ω a b)) := by
  induction l generalizing F B a b with
  | nil => exact h 0 (by simp [switches]) a b
  | cons i l ih =>
    simp only [byParity]
    apply ih
    intro y hy j k
    simp only [markedEdge,parityBond,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
    have h₀ := h _ (switches_update hy i (z:=0) (by simp)) j k
    have h₁ := h _ (switches_update hy i (z:=1) (by simp)) j k
    have hn := h _ (switches_update hy i (z:=-1) (by simp)) j k
    exact Tendsto.const_mul _ ((h₁.sub h₀).add ((hn.sub h₀).const_mul _))

theorem parity_commute [Fintype D] (s : Finset I) {P : Operator D} {ω : Ω}
    (h : ∀ y ∈ switches l, Commute P (F y ω)) : Commute P (byParity s l F 0 ω) := by
  induction l generalizing F with
  | nil => exact h 0 (by simp [switches])
  | cons i l ih =>
    rw [byParity]
    apply ih
    intro y hy
    have h₀ := h _ (switches_update hy i (z:=0) (by simp))
    have h₁ := h _ (switches_update hy i (z:=1) (by simp))
    have hn := h _ (switches_update hy i (z:=-1) (by simp))
    exact ((h₁.sub_right h₀).add_right ((hn.sub_right h₀).smul_right _)).smul_right _

end Monitoring.Bond