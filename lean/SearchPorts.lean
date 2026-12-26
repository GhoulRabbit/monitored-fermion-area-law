import SearchBook

/-! Covers describe the odd vertical ports carried by a block. A request
is the opposite port of an occupied interior bond. External legs create
no request. The first step may instead specify a horizontal cut edge. -/
noncomputable section
namespace Monitoring.Search
open Finset
variable {H C P : Type*} [DecidableEq H] [DecidableEq P]

structure Ports (H P : Type*) where
  gives : H → Finset P
  asks : H → Finset P

namespace Ports
variable (A : Ports H P)

def waiting (u : Finset H) := u.biUnion A.asks \ u.biUnion A.gives

def permit (start : H → Prop) (u : Finset H) (a : H) :=
  if u = ∅ then start a else
    ∃ hn : (A.waiting u).Nonempty, Classical.choose hn ∈ A.gives a

structure Complete (t : Finset H) : Prop where
  closed : t.biUnion A.asks ⊆ t.biUnion A.gives
  unique : (↑t : Set H).PairwiseDisjoint A.gives
  connected : ∀ u ⊂ t, u.Nonempty →
    ∃ a ∈ u, ∃ b ∈ t \ u, ∃ j ∈ A.asks a, j ∈ A.gives b

variable {A} {t u : Finset H} {start : H → Prop}

theorem Complete.pending (ht : A.Complete t) (hu : u ⊂ t) (hn : u.Nonempty) :
    (A.waiting u).Nonempty := by
  obtain ⟨a,ha,b,hb,j,hj,he⟩ := ht.connected u hu hn
  obtain ⟨hbt,hbu⟩ := mem_sdiff.mp hb
  refine ⟨j,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,ha,hj⟩,?_⟩⟩
  intro h
  obtain ⟨d,hd,hj'⟩ := mem_biUnion.mp h
  have hne : b ≠ d := fun e => hbu (e.symm ▸ hd)
  exact disjoint_left.mp (ht.unique hbt (hu.1 hd) hne) he hj'

theorem Complete.extends_set (ht : A.Complete t)
    (hs : ∃ a ∈ t, start a) (hu : u ⊂ t) :
    ∃ a ∈ t \ u, A.permit start u a := by
  rcases u.eq_empty_or_nonempty with rfl|hn
  · obtain ⟨a,ha,h⟩ := hs
    exact ⟨a,by simpa using ha,by simpa [permit] using h⟩
  have hr := ht.pending hu hn
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp (Classical.choose_spec hr)
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp (ht.closed (mem_biUnion.mpr ⟨a,hu.1 ha,hj⟩))
  have hbu : b ∉ u := fun h => hj' (mem_biUnion.mpr ⟨b,h,he⟩)
  exact ⟨b,mem_sdiff.mpr ⟨hb,hbu⟩,by rw [permit,if_neg hn.ne_empty]; exact ⟨hr,he⟩⟩

theorem Complete.minimal (ht : A.Complete t) (hu : A.Complete u)
    (hs : u ⊆ t) (hn : u.Nonempty) : t = u := by
  by_contra he
  obtain ⟨j,hj⟩ := ht.pending (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩) hn
  exact (mem_sdiff.mp hj).2 (hu.closed (mem_sdiff.mp hj).1)

variable {s : Finset C} {parts : C → Finset H}

theorem searchable (hc : ∀ c ∈ s, A.Complete (parts c))
    (hs : ∀ c ∈ s, ∃ a ∈ parts c, start a)
    (he : Set.InjOn parts ↑s) :
    Searchable s parts (A.permit start) := by
  have hn (c : C) (h : c ∈ s) : (parts c).Nonempty := by
    obtain ⟨a,ha,_⟩ := hs c h
    exact ⟨a,ha⟩
  refine ⟨hn,fun c h _ hu => (hc c h).extends_set (hs c h) hu,?_⟩
  exact fun c h d g hu => he h g ((hc d g).minimal (hc c h) hu (hn c h)).symm

end Ports
end Monitoring.Search