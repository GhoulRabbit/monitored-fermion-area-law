import TwistRemote
import TwistArrival

/-! A single block of a layer, with an arbitrary collection of passthrough
sites. These sites need no new projection. -/
noncomputable section
namespace Monitoring.Twist
open Matrix MeasureTheory Finset
universe v
variable {k : ℕ} {C J : Type*} [DecidableEq C] [DecidableEq J] [Fintype J]
    {Ω Λ : Type v} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
    {Z : Ω → Twin k J} {A : Λ → DoubleOp (Occ k × J)}
    {R S cut : C → Occ k} {L : List C} {t u : Finset C} {a b : ℝ}

theorem Schedule.partial_block (p : Schedule J L cut ξ Z S u b) (D r s : Occ k)
    (ht : t ⊆ L.toFinset) (hd : Disjoint t u)
    (hc : ∀ c ∈ t, R c = cut c) (ho : ∀ c ∈ t, ∃ T, R c = exposed D r T ∧
      (∀ x, oddOn (T \ D) (Z x)) ∧
      ∀ y, ∀ j ∈ T, j ∉ D → Commute (siteG J j) (A y))
    (ha : 0 ≤ a) (hA : entrywise A)
    (h : ∀ X : Twin k J, oddOn (D ∩ s) X →
      recordPrice η (fun y => applyTwin (A y) X) (a * schmidtSum X))
    (transport : ∀ c ∈ u, ∃ T, R c = exposed D r T ∧ S c = exposed D s T ∧
      ∀ y, Commute (regionG J T) (A y)) :
    Schedule J L cut (ξ.prod η) (fun q => applyTwin (through D r s (A q.2)) (Z q.1))
      R (t ∪ u) (a*b) := by
  refine Schedule.next (η:=η) (A:=fun y => through D r s (A y)) p ht hc hd
    ∅ (by simp [oddOn]) ha (through_entries D r s hA)
    (fun X _ => through_price D r s ha h X) ?_ ?_
  · intro y c hu
    obtain ⟨T,hr,hs,e⟩ := transport c hu
    rw [hr,hs]
    exact free_transport D r s T (e y)
  · intro x y c hct
    obtain ⟨T,hr,hx,he⟩ := ho c hct
    rw [hr]
    exact through_exposed D r s T (he y) (hx x)

end Monitoring.Twist
