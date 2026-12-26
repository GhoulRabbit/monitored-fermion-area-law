import TwistLocal

/-! The same component may still have odd sites in other blocks.
Keep those sites in the generator during the local update. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory
variable {k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def exposed (D s T : Occ k) := T \ (D \ s)

theorem exposed_inside {D T : Occ k} (s : Occ k) (ht : T ⊆ D) :
    exposed D s T = T ∩ s := by
  ext i
  by_cases h : i ∈ T
  · simp [exposed,h,ht h]
  · simp [exposed,h]

theorem exposed_outside {D T : Occ k} (s : Occ k) (ht : Disjoint T D) :
    exposed D s T = T := by
  ext i
  by_cases h : i ∈ T
  · simp [exposed,h,disjoint_left.mp ht h]
  · simp [exposed,h]

theorem exposed_trim (D s T : Occ k) :
    regionG J (exposed D s T) * mask J D s = regionG J T * mask J D s := by
  unfold regionG exposed
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_subset sdiff_subset
  intro i hi hn
  have h := of_not_not (fun h => hn (mem_sdiff.mpr ⟨hi,h⟩))
  obtain ⟨hD,hs⟩ := mem_sdiff.mp h
  rw [← mask_sum,Finset.mul_sum]
  apply sum_eq_zero
  intro a ha
  exact sector_dead a i (fun x => hs (((mem_filter.mp ha).2 i hD).mp x))

theorem exposed_left (D s T : Occ k) :
    mask J D s * regionG J (exposed D s T) = mask J D s * regionG J T := by
  rw [(mask_commute D s _).eq,(mask_commute D s T).eq,exposed_trim]

theorem free_transport (D r s T : Occ k) {A : DoubleOp (Occ k × J)}
    (h : Commute (regionG J T) A) :
    travels (regionG J (exposed D r T)) (regionG J (exposed D s T)) (through D r s A) := by
  unfold travels through
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,exposed_trim,
    ← (mask_commute D r T).eq,Matrix.mul_assoc (mask J D r) _ A,h.eq,
    Matrix.mul_assoc (mask J D r * A),exposed_left,(mask_commute D s T).eq]
  simp only [Matrix.mul_assoc]

end Monitoring.Twist
