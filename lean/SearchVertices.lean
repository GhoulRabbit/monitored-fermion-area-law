import SearchFrontier

/-! A block reached from one vertex gains at most one vertex per
horizontal edge. The same statement handles an arbitrary set of initial
vertices. A cycle contributes an edge even when it adds no vertex. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {s : Finset V} {t : Finset E}

omit [DecidableEq E] in
theorem one_more {r : Finset V} {x : V} (hx : x ∈ s) (hr : x ∈ r)
    (h2 : r.card ≤ 2) : (s ∪ r).card ≤ s.card+1 := by
  have h : 0 < (s ∩ r).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hr⟩⟩
  have := card_union_add_card_inter s r
  omega

theorem Reached.size (hr : Reached ends s t) (h2 : ∀ e, (ends e).card ≤ 2) :
    (s ∪ t.biUnion ends).card ≤ s.card+t.card := by
  let pool := t.powerset.filter (fun u => (s ∪ u.biUnion ends).card ≤ s.card+u.card)
  have he : ∅ ∈ pool := by simp [pool]
  obtain ⟨u,hu,hm⟩ := exists_max_image pool Finset.card ⟨∅,he⟩
  obtain ⟨ht,hc⟩ := mem_filter.mp hu
  have ht' := mem_powerset.mp ht
  by_cases h : u = t
  · rwa [h] at hc
  obtain ⟨e,hed,x,hx,he'⟩ := hr _ (Finset.ssubset_iff_subset_ne.mpr ⟨ht',h⟩)
  obtain ⟨et,eu⟩ := mem_sdiff.mp hed
  have hg := one_more hx he' (h2 e)
  have heq : s ∪ (insert e u).biUnion ends = (s ∪ u.biUnion ends) ∪ ends e := by
    rw [biUnion_insert, union_comm (ends e),union_assoc]
  have hg' : insert e u ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset et ht'),?_⟩
    rw [heq,card_insert_of_not_mem eu]
    omega
  have hbad := hm _ hg'
  rw [card_insert_of_not_mem eu] at hbad
  omega

theorem Reached.ports {v : V} (hr : Reached ends {v} t)
    (h2 : ∀ e, (ends e).card ≤ 2) :
    (({v} ∪ t.biUnion ends) ×ˢ (univ : Finset Bool)).card ≤ 2*(t.card+1) := by
  have h := hr.size h2
  rw [card_singleton] at h
  rw [card_product,card_univ,Fintype.card_bool]
  omega

end Monitoring.Frontier