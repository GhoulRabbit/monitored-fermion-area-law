import SearchDiameter
import SearchCrossing

/-! A boundary edge can be rooted at a fixed endpoint even when
the component was first discovered from the other endpoint. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports
variable {E V H : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v w : V} {t : Finset E}

theorem Reached.reroot (h : Reached ends {v} t) (hw : w ∈ {v} ∪ t.biUnion ends) :
    Reached ends {w} t := by
  rcases mem_union.mp hw with hw0|hw1
  · rwa [mem_singleton.mp hw0]
  intro u hu
  obtain ⟨e,he,x,hx,he'⟩ := h u hu
  rcases mem_union.mp hx with hx|hx
  · obtain rfl := mem_singleton.mp hx
    rcases u.eq_empty_or_nonempty with rfl|hu'
    · obtain ⟨f,hf,hfw⟩ := mem_biUnion.mp hw1
      exact ⟨f,by simpa using hf,w,mem_union_left _ (mem_singleton_self w),hfw⟩
    have hh : t \ u ⊂ t := by
      obtain ⟨f,hf⟩ := hu'
      exact ⟨sdiff_subset,fun h1 => (mem_sdiff.mp (h1 (hu.1 hf))).2 hf⟩
    obtain ⟨f,hf,y,hy,hf'⟩ := h _ hh
    have hf'' : f ∈ u := by
      obtain ⟨ht,hno⟩ := mem_sdiff.mp hf
      exact Classical.byContradiction fun hfu => hno (mem_sdiff.mpr ⟨ht,hfu⟩)
    rcases mem_union.mp hy with hy|hy
    · obtain rfl := mem_singleton.mp hy
      exact ⟨e,he,_,mem_union_right _ (mem_biUnion.mpr ⟨f,hf'',hf'⟩),he'⟩
    obtain ⟨g,hg,hg'⟩ := mem_biUnion.mp hy
    exact ⟨g,hg,y,mem_union_right _ (mem_biUnion.mpr ⟨f,hf'',hf'⟩),hg'⟩
  exact ⟨e,he,x,mem_union_right _ hx,he'⟩

theorem Reached.same_support (h : Reached ends {v} t) (hne : t ≠ ∅) :
    {v} ∪ t.biUnion ends = t.biUnion ends := by
  obtain ⟨e,he,x,hx,he'⟩ := h ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,Ne.symm hne⟩)
  have hx' : x = v := by simpa using hx
  subst x
  exact union_eq_right.mpr (singleton_subset_iff.mpr
    (mem_biUnion.mpr ⟨e,(mem_sdiff.mp he).1,he'⟩))

variable {edge sig : H → Finset E} {mask : H → Finset V} {U : Finset H}

theorem Signed.reroot (h : Signed ends v U edge sig mask)
    (hw : ∀ i ∈ U, w ∈ (edge i).biUnion ends) : Signed ends w U edge sig mask := by
  refine ⟨fun i hi => (h.reaches i hi).reroot (mem_union_right _ (hw i hi)),?_,h.support,h.unique⟩
  intro i hi
  have hn : edge i ≠ ∅ := by
    intro he
    have hh := hw i hi
    simp [he] at hh
  have hs := h.inside i hi
  rw [(h.reaches i hi).same_support hn] at hs
  exact hs.trans subset_union_right

end Monitoring.Frontier