import SearchLedger
import Mathlib.Data.Finset.Powerset

/-! A graph is presented by the endpoints of each edge, allowing even
parallel edges. Reachability is expressed by a cut condition on any
proper partial collection. A round inspects all edges at one vertex. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

def Reached (ends : E → Finset V) (s : Finset V) (t : Finset E) : Prop :=
  ∀ u ⊂ t, ∃ e ∈ t \ u, ∃ v ∈ s ∪ u.biUnion ends, v ∈ ends e

def batch (ends : E → Finset V) (v : V) (t : Finset E) :=
  t.filter (fun e => v ∈ ends e)

def after (ends : E → Finset V) (s : Finset V) (v : V) (b : Finset E) :=
  s.erase v ∪ b.biUnion (fun e => (ends e).erase v)

variable {ends : E → Finset V} {s : Finset V} {u t : Finset E} {v : V}

theorem Reached.no_start (h : Reached ends ∅ t) : t = ∅ := by
  by_contra hn
  obtain ⟨e,_,x,hx,_⟩ := h ∅ (Finset.ssubset_iff_subset_ne.mpr
    ⟨empty_subset _,Ne.symm hn⟩)
  simp at hx

omit [DecidableEq E] in
theorem batch_inc (ends : E → Finset V) (v : V) (t : Finset E) :
    batch ends v t ⊆ t := filter_subset _ _

theorem Reached.rest (h : Reached ends s t) (v : V) :
    Reached ends (after ends s v (batch ends v t)) (t \ batch ends v t) := by
  let b := batch ends v t
  intro u hu
  have hu' : u ⊂ t \ b := hu
  have hs : b ∪ u ⊂ t := by
    refine ⟨union_subset (batch_inc _ _ _) (hu'.1.trans sdiff_subset),?_⟩
    intro he
    apply hu'.2
    intro e h'
    obtain ⟨ht,hb⟩ := mem_sdiff.mp h'
    exact (mem_union.mp (he ht)).resolve_left hb
  obtain ⟨e,he,x,hx,hm⟩ := h _ hs
  obtain ⟨ht,hne⟩ := mem_sdiff.mp he
  obtain ⟨hb,hn⟩ := not_or.mp (mt mem_union.mpr hne)
  have hnv : x ≠ v := by
    intro h'
    subst x
    exact hb (mem_filter.mpr ⟨ht,hm⟩)
  refine ⟨e,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,hb⟩,hn⟩,x,?_,hm⟩
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hnv,hx⟩))
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hx
  rcases mem_union.mp ha with ha|ha
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,mem_erase.mpr ⟨hnv,ha'⟩⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,ha'⟩)

omit [DecidableEq E] in
theorem after_card (h2 : ∀ e, (ends e).card ≤ 2) (hv : v ∈ s) :
    (after ends s v (batch ends v t)).card + 1 ≤ s.card + (batch ends v t).card := by
  have h : ((batch ends v t).biUnion (fun e => (ends e).erase v)).card ≤
      (batch ends v t).card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _e ∈ batch ends v t, 1 := by
        refine sum_le_sum fun e he => ?_
        rw [card_erase_of_mem (mem_filter.mp he).2]
        have := h2 e
        omega
      _ = _ := by simp
  unfold after
  have h' := card_union_le (s.erase v) ((batch ends v t).biUnion
    (fun e => (ends e).erase v))
  have hv' := card_pos.mpr ⟨v,hv⟩
  rw [card_erase_of_mem hv] at h'
  omega

theorem after_room (h2 : ∀ e, (ends e).card ≤ 2) (hv : v ∈ s) {n : ℕ}
    (h : s.card + t.card ≤ n+1) :
    (after ends s v (batch ends v t)).card + (t \ batch ends v t).card ≤ n := by
  have h' := after_card (t:=t) h2 hv
  have h'' := card_le_card (batch_inc ends v t)
  rw [card_sdiff (batch_inc _ _ _)]
  omega

end Monitoring.Frontier