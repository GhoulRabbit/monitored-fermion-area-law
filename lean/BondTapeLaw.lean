import BondFamily

/-! A nonzero product has a nonzero slab term at every time,
with both masks in place. Hence the sitewise symmetry applies
locally at every level of the same history. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame
open scoped Classical
variable {I J Ω : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {h : Tape k I n}

theorem read_live {j : ℕ} (hh : h ∈ (tape J A U n).live) (hj : j ≤ n) :
    read n h j ∈ (Histories.slab J (A j) (U j)).live := by
  induction n with
  | zero =>
    have e : j = 0 := by omega
    subst j
    exact hh
  | succ n ih =>
    let B := Histories.slab J (A (n+1)) (U (n+1))
    let T := tape J A U n
    obtain ⟨hm,ω,hn⟩ := (tape J A U _).survive hh
    have ha := mem_product.mp (mem_filter.mp hm).1
    have hp : B.term h.1 ω * T.term h.2 ω ≠ 0 := by
      rw [Histories.term_mul,if_pos (mem_filter.mp hm).2]
      exact hn
    by_cases he : j = n+1
    · subst j
      rw [read,if_pos rfl]
      exact mem_filter.mpr ⟨ha.1,ω,left_ne_zero_of_mul hp⟩
    rw [read,if_neg he]
    exact ih (mem_filter.mpr ⟨ha.2,ω,right_ne_zero_of_mul hp⟩) (by omega)

def balanced (ends : I → Occ k) (h : Tape k I n) : Prop :=
  ∀ j : Fin (n+1), Law ends (read n h j.val) ∧
    (read n h j.val).1.2 ⊆ (read n h j.val).1.1

theorem balanced_of_live
    (hf : ∀ j x, Flip (atSite x) (fun e => decide (x ∈ ends e)) (U j))
    (hh : h ∈ (tape J A U n).live) : balanced ends h := by
  intro j
  have hl := read_live hh (by omega : j.val ≤ n)
  have hs := (Histories.slab J (A j.val) (U j.val)).survive hl
  exact ⟨slab_sign (hf j.val) hl,(mem_choices.mp (mem_product.mp hs.1).1).2⟩

theorem Law.trimmed {i : Face k I} (he : Law ends i) [Fintype I] (D : Occ k)
    (closed : ∀ e ∈ i.1.1 ∩ touched ends D, ends e ⊆ D) :
    Law ends (trim (touched ends D) D i) := by
  intro x
  simp only [trim]
  by_cases hx : x ∈ D
  · have hu (s : Occ k) : Frontier.bit x (s ∩ D) = Frontier.bit x s := by
      simp [Frontier.bit,hx]
    rw [hu,hu,he x]
    congr 1
    unfold Frontier.incidentSign
    refine Eq.trans ?_ (show (∏ e ∈ i.1.1 ∩ touched ends D,
        edgeSign (fun e => decide (x ∈ ends e)) e (decide (e ∈ i.1.2))) = _ from ?_)
    · symm
      apply prod_subset inter_subset_left
      intro e ha hb
      have hn : x ∉ ends e := fun hh => hb (mem_inter.mpr ⟨ha,mem_touched.mpr ⟨x,hx,hh⟩⟩)
      simp [edgeSign,hn]
    refine prod_congr rfl fun e he => ?_
    simp [(mem_inter.mp he).2]
  have ho : x ∉ (i.1.1 ∩ touched ends D).biUnion ends := by
    intro hm
    obtain ⟨e,he,ha⟩ := mem_biUnion.mp hm
    exact hx (closed e he ha)
  rw [incident_outside ho]
  simp [Frontier.bit,hx]

end Monitoring.Bond
