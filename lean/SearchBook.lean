import SearchWalk

/-! Canonical histories from local requests. The finite collections are
antichains because a finished connected component has no unmatched port.
Search order is chosen by the visited set, not by the ambient record. -/
noncomputable section
namespace Monitoring.Search
open Finset
variable {H C : Type*} [DecidableEq H] [Fintype H] [Inhabited H]

structure Searchable (s : Finset C) (parts : C → Finset H)
    (ok : Finset H → H → Prop) : Prop where
  start : ∀ c ∈ s, (parts c).Nonempty
  grow : ∀ c ∈ s, ∀ u ⊂ parts c, ∃ a ∈ parts c \ u, ok u a
  stop : ∀ c ∈ s, ∀ d ∈ s, parts c ⊆ parts d → c = d

variable {s : Finset C} {parts : C → Finset H} {ok : Finset H → H → Prop}
    {B : ℝ} {w : C → ℝ} {p : H → ℝ}

def Searchable.ledger (hs : Searchable s parts ok)
    (hp : ∀ a, 0 ≤ p a)
    (h0 : ∑ a, tariff ok p ∅ a ≤ B)
    (h1 : ∀ u : Finset H, u.Nonempty → ∑ a, tariff ok p u a ≤ 1)
    (hw : ∀ c ∈ s, w c ≤ ∏ a ∈ parts c, p a) : Rooted H s w B := by
  classical
  have order (c : C) : ∃ l, c ∈ s → Walk ok ∅ l ∧ l.Nodup ∧ l.toFinset = parts c := by
    by_cases hc : c ∈ s
    · obtain ⟨l,hl⟩ := realize (hs.grow c hc)
      exact ⟨l,fun _ => hl⟩
    exact ⟨[],fun h => False.elim (hc h)⟩
  choose code hc using order
  let head := fun c => (code c).headD default
  let rest := fun c => (code c).tail
  have whole (c : C) (h : c ∈ s) : head c :: rest c = code c := by
    have hn : code c ≠ [] := by
      intro he
      have hm := hs.start c h
      rw [← (hc c h).2.2,he,List.toFinset_nil] at hm
      exact not_nonempty_empty hm
    unfold head rest
    cases he : code c with
    | nil => exact (hn he).elim
    | cons a l => rfl
  refine ⟨head,rest,tariff ok p ∅,(fun a => cost ok p {a}),Fintype.card H,
    ?_,h0,?_,?_,?_,?_⟩
  · intro a
    unfold tariff
    split
    · exact hp _
    exact le_rfl
  · intro a
    constructor
    · intro r b
      simp only [cost,tariff]
      split
      · exact hp _
      exact le_rfl
    intro r
    exact h1 ({a} ∪ r.toFinset) ⟨a,mem_union_left _ (mem_singleton_self _)⟩
  · intro c h
    have hl := (hc c h).2.1
    have hcard := card_le_univ (code c).toFinset
    rw [List.toFinset_card_of_nodup hl] at hcard
    rw [← whole c h,List.length_cons] at hcard
    omega
  · intro c h d g z e
    change (head c :: rest c) ++ z = head d :: rest d at e
    rw [whole c h,whole d g] at e
    apply hs.stop c h d g
    rw [← (hc c h).2.2,← (hc d g).2.2,← e,List.toFinset_append]
    exact subset_union_left
  · intro c h
    have h' := hc c h
    have ht := h'.1.paid p h'.2.1
    rw [h'.2.2,← whole c h,historyMass] at ht
    exact (hw c h).trans_eq (by simpa [cost] using ht.symm)

end Monitoring.Search