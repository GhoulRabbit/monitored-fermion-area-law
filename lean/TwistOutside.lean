import TwistBlock
import TwistPartial

/-! Reassembling the exterior instrument needs no factor. The earlier
physical record can supply the initial condition of a schedule. -/
noncomputable section
namespace Monitoring.Twist
open Matrix MeasureTheory Finset Frame Clip Sector
open scoped Kronecker
universe v
variable {k : ℕ} {C J : Type*} [DecidableEq C] [DecidableEq J] [Fintype J]
    {Ω Λ : Type v} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {K : Ω → Mat k} {V : Λ → Mat k}
    {Z : Ω → Twin k J} {L : List C} {cut R : C → Occ k} {t : Finset C} {b : ℝ}

theorem physical_entries (hk : Sector.complete ξ K) :
    entrywise (fun ω => pairOp J (K ω)) := by
  have h : vectorBound ξ (fun ω => onFirst J (K ω)) 1 := hk.bound.vector.spectator
  intro x y
  simp only [pairOp,kronecker_apply]
  exact (h.1 _ _).mul (h.1 _ _)

theorem Schedule.physical (hk : Sector.complete ξ K) (X : Twin k J) :
    Schedule J L cut ξ (fun ω => applyTwin (pairOp J (K ω)) X) R ∅ (schmidtSum X) :=
  Schedule.start (twin_price hk X) (empty_subset _) (by simp) (by simp)

theorem Schedule.unit_input (hk : Sector.complete ξ K) {X Y : Matrix (Occ k) J ℂ}
    (hx : probabilityWeight X = 1) (hy : probabilityWeight Y = 1) :
    Schedule J L cut ξ (fun ω => applyTwin (pairOp J (K ω)) (join X Y)) R ∅ 1 := by
  simpa only [join_unit hx hy] using
    Schedule.physical (L:=L) (cut:=cut) (R:=R) hk (join X Y)

variable [SFinite ξ] [SFinite η]

theorem Schedule.exterior (p : Schedule J L cut ξ Z R t b) (hk : Sector.complete η V)
    (h : ∀ y, ∀ c ∈ t, Commute (regionG J (R c)) (pairOp J (V y))) :
    Schedule J L cut (ξ.prod η) (fun q => applyTwin (pairOp J (V q.2)) (Z q.1)) R t b := by
  have g : ∀ X : Twin k J, oddOn ∅ X →
      recordPrice η (fun y => applyTwin (pairOp J (V y)) X) (1 * schmidtSum X) := by
    intro X _
    rw [one_mul]
    exact twin_price hk X
  have e := Schedule.next (R:=R) (t:=∅) (η:=η) (A:=fun y => pairOp J (V y))
    (a:=1) p (empty_subset _) (by simp) (by simp) ∅ (by simp [oddOn])
    zero_le_one (physical_entries hk) g (fun y c hc => (h y c hc).eq) (by simp)
  rwa [one_mul,empty_union] at e

end Monitoring.Twist
