import SearchCompensate
import TwistGraphRows

/-! From a row expansion split into open and closed histories to
a single spatial bill per site. The two Majorana coordinates use
the same closed histories, without a second charge per origin. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Components Matrix MeasureTheory Frame Clip Sector Covariance
variable {Ω J C : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq C]
    {ξ : Measure Ω} {m n : ℕ} {T B : ℝ} {s : Finset C} {d : ℕ → ℝ}
    {Z : Ω → Matrix (Occ (m+n)) J ℂ}

theorem charges (hz : entrywise Z) (src : C → ℕ) (top : Fin m → Finset C)
    (hsrc : ∀ c ∈ s, src c ∈ range m)
    (hs : ∀ i, Disjoint (top i) s) (w : C → ℝ) (hw : ∀ c ∈ s, 0 ≤ w c)
    (hB : ∑ c ∈ s, w c ≤ B)
    (Y : Mode m → C → Ω → Mat (m+n))
    (hrow : ∀ i : Mode m, rowExpansion ξ Z i
      (top i.1 ∪ s.filter (fun c => src c = i.1.val)) (Y i))
    (f : Fin m → C → ℝ)
    (ht : ∀ i, ∑ c ∈ top i, f i c ≤ T)
    (ht' : ∀ i : Mode m, ∀ c ∈ top i.1, recordPrice ξ (Y i c) (f i.1 c))
    (hc : ∀ i : Mode m, ∀ c ∈ s, src c = i.1.val →
      recordPrice ξ (Y i c) (d i.1.val * w c)) :
    chargedRows ξ Z d T B := by
  let bill := fun i => ∑ c ∈ s with src c = i, w c
  refine ⟨bill,fun i _ => sum_nonneg fun c h => hw c (mem_filter.mp h).1,?_,?_⟩
  · unfold bill
    rwa [sum_fiberwise_of_maps_to hsrc w]
  intro i
  have hi := mean_row hz (hrow i) (fun c h => by
    rcases mem_union.mp h with h'|h'
    · exact (ht' i c h').2.1
    obtain ⟨h1,h2⟩ := mem_filter.mp h'
    exact (hc i c h1 h2).2.1)
  refine ⟨hi.1,hi.2.trans ?_⟩
  rw [sum_union (Disjoint.mono_right (filter_subset _ _) (hs i.1)),add_comm]
  apply add_le_add
  · unfold bill
    rw [mul_sum]
    refine sum_le_sum fun c h => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact (hc i c h1 h2).2.2
  exact (sum_le_sum fun c h => (ht' i c h).2.2).trans (ht i.1)

end Monitoring.Frontier