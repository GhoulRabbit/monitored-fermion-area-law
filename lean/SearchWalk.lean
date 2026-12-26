import Rooted

/-! A deterministic exploration of a finite connected collection.
The next condition depends on the visited set only. Its price may be
different at the first step, as in a search restarted on a cut edge. -/
noncomputable section
namespace Monitoring.Search
open Finset
variable {H : Type*} [DecidableEq H]

def Walk (ok : Finset H → H → Prop) : Finset H → List H → Prop
  | _, [] => True
  | u, a::l => ok u a ∧ a ∉ u ∧ Walk ok (insert a u) l

variable {ok : Finset H → H → Prop} {t u : Finset H} {l : List H}

theorem realize (grow : ∀ u ⊂ t, ∃ a ∈ t \ u, ok u a) :
    ∃ l, Walk ok ∅ l ∧ l.Nodup ∧ l.toFinset = t := by
  suffices ∀ n : ℕ, ∀ u ⊆ t, (t \ u).card ≤ n →
      ∃ l, Walk ok u l ∧ l.Nodup ∧ l.toFinset = t \ u by
    simpa only [sdiff_empty] using this (t \ ∅).card ∅ (empty_subset _) le_rfl
  intro n
  induction n with
  | zero =>
    intro u _ hc
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    exact ⟨[],trivial,List.nodup_nil,by simp [he]⟩
  | succ n ih =>
    intro u hu hc
    by_cases he : t ⊆ u
    · exact ⟨[],trivial,List.nodup_nil,by simp [sdiff_eq_empty_iff_subset.mpr he]⟩
    obtain ⟨a,ha,hg⟩ := grow u ⟨hu,he⟩
    obtain ⟨hat,hau⟩ := mem_sdiff.mp ha
    have hr : t \ insert a u = (t \ u).erase a := by
      ext i
      simp only [mem_sdiff,mem_insert,not_or,mem_erase]
      tauto
    have hlt : (t \ insert a u).card ≤ n := by
      rw [hr, card_erase_of_mem ha]
      omega
    obtain ⟨l,hw,hd,hl⟩ := ih (insert a u) (insert_subset hat hu) hlt
    rw [hr] at hl
    have hn : a ∉ l := by
      rw [← List.mem_toFinset,hl]
      simp
    refine ⟨a::l,⟨hg,hau,hw⟩,List.nodup_cons.mpr ⟨hn,hd⟩,?_⟩
    rw [List.toFinset_cons,hl,insert_erase ha]

open scoped Classical in
def tariff (ok : Finset H → H → Prop) (p : H → ℝ) (u : Finset H) (a : H) :=
    if ok u a then p a else 0

def cost (ok : Finset H → H → Prop) (p : H → ℝ) (u : Finset H) (r : List H) :=
    tariff ok p (u ∪ r.toFinset)

theorem Walk.paid (p : H → ℝ) (hw : Walk ok u l) (hd : l.Nodup) :
    historyMass l (cost ok p u) = ∏ a ∈ l.toFinset, p a := by
  classical
  induction l generalizing u with
  | nil => simp [historyMass]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hd
    obtain ⟨ho,_,ht⟩ := hw
    have he : (fun r => cost ok p u (a :: r)) = cost ok p (insert a u) := by
      funext r
      simp [cost]
    rw [historyMass, he, ih ht hl, List.toFinset_cons,
      prod_insert (by simpa only [List.mem_toFinset] using ha)]
    simp [cost,tariff,ho]

end Monitoring.Search