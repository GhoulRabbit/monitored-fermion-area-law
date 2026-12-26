import TwistLocal
import TwistArrival

/-! A step of the schedule with only the incident labels fixed.
The lower projection ensures the local odd-sector estimate applies,
so no hypothesis on the incoming vector is needed for the block. -/
noncomputable section
namespace Monitoring.Twist
open Matrix MeasureTheory Finset
universe v
variable {k : ℕ} {C J : Type*} [DecidableEq C] [DecidableEq J] [Fintype J]
    {Ω Λ : Type v} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
    {Z : Ω → Twin k J} {A : Λ → DoubleOp (Occ k × J)}
    {R S cut : C → Occ k} {L : List C} {t u : Finset C} {a b : ℝ}

theorem Schedule.block (p : Schedule J L cut ξ Z S u b) (D r s : Occ k)
    (ht : t ⊆ L.toFinset) (hd : Disjoint t u)
    (hc : ∀ c ∈ t, R c = cut c) (ho : ∀ c ∈ t, R c ⊆ D ∩ r)
    (ha : 0 ≤ a) (hA : entrywise A)
    (h : ∀ X : Twin k J, oddOn (D ∩ s) X →
      recordPrice η (fun y => applyTwin (A y) X) (a * schmidtSum X))
    (transport : ∀ c ∈ u, ∃ T ⊆ D, R c = T ∩ r ∧ S c = T ∩ s ∧
      ∀ y, Commute (regionG J T) (A y)) :
    Schedule J L cut (ξ.prod η) (fun q => applyTwin (through D r s (A q.2)) (Z q.1))
      R (t ∪ u) (a*b) := by
  refine Schedule.next (η:=η) (A:=fun y => through D r s (A y)) p ht hc hd
    ∅ (by simp [oddOn]) ha (through_entries D r s hA)
    (fun X _ => through_price D r s ha h X) ?_ ?_
  · intro y c hu
    obtain ⟨T,hT,hr,hs,e⟩ := transport c hu
    rw [hr,hs]
    exact through_transport D r s T hT (e y)
  · intro x y c hct j hj
    exact through_odd D r s (A y) (Z x) j (ho c hct hj)

end Monitoring.Twist
