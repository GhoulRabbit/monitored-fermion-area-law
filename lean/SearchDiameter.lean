import SearchVertices
import SearchGeometry

/-! Horizontal diameter on a chain is bounded by the number of
occupied distinct bonds, including paths that revisit vertices. -/
namespace Monitoring.Frontier
open Finset Search Search.Ports

variable {E V : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V} {t : Finset E} {f : V → ℕ}

def Nearest (ends : E → Finset V) (f : V → ℕ) : Prop :=
  ∀ e, ∀ i ∈ ends e, ∀ j ∈ ends e, f j ≤ f i+1

theorem Reached.diameter (hr : Reached ends {v} t) (hn : Nearest ends f) :
    ∀ i ∈ {v} ∪ t.biUnion ends, ∀ j ∈ {v} ∪ t.biUnion ends, f j ≤ f i+t.card := by
  classical
  let S := fun u : Finset E => {v} ∪ u.biUnion ends
  let pool := t.powerset.filter (fun u => ∀ i ∈ S u, ∀ j ∈ S u, f j ≤ f i+u.card)
  have he : ∅ ∈ pool := by simp [pool,S]
  obtain ⟨u,hu,hm⟩ := exists_max_image pool Finset.card ⟨∅,he⟩
  obtain ⟨ht,hc⟩ := mem_filter.mp hu
  have ht' := mem_powerset.mp ht
  by_cases h : u = t
  · rwa [h] at hc
  obtain ⟨e,hed,x,hx,he'⟩ := hr _ (Finset.ssubset_iff_subset_ne.mpr ⟨ht',h⟩)
  obtain ⟨et,eu⟩ := mem_sdiff.mp hed
  have heq : S (insert e u) = S u ∪ ends e := by
    unfold S
    rw [biUnion_insert,union_comm (ends e),union_assoc]
  have hg : insert e u ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset et ht'),?_⟩
    rw [heq,card_insert_of_not_mem eu]
    intro i hi j hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · have h1 := hc i hi j hj
      omega
    · have h1 := hc i hi x hx
      have h2 := hn e x he' j hj
      omega
    · have h1 := hc x hx j hj
      have h2 := hn e i hi x he'
      omega
    · have h1 := hn e i hi j hj
      omega
  have hbad := hm _ hg
  rw [card_insert_of_not_mem eu] at hbad
  omega

theorem Reached.pos (hr : Reached ends {v} t) (hn : Nearest ends f) :
    ∀ i ∈ ({v} ∪ t.biUnion ends).image f, ∀ j ∈ ({v} ∪ t.biUnion ends).image f,
      j ≤ i+t.card := by
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact hr.diameter hn a ha b hb

end Monitoring.Frontier