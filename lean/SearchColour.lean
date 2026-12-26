import SearchFaces
import SearchMoment

/-! A component whose terminal sites have different colours contains
a horizontal edge of the cut, regardless of which label was used as
the source. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports
variable {E V H P : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V} {t : Finset E} {paint : V → Bool}
    {edge sig : H → Finset E} {mask : H → Finset V}

def crosses (ends : E → Finset V) (paint : V → Bool) (e : E) : Prop :=
  ∃ x ∈ ends e, ∃ y ∈ ends e, paint x ≠ paint y

theorem Reached.monochrome (h : Reached ends {v} t)
    (hc : ∀ e ∈ t, ¬crosses ends paint e) :
    ∀ x ∈ {v} ∪ t.biUnion ends, paint x = paint v := by
  classical
  let u := t.filter (fun e => ∀ x ∈ ends e, paint x = paint v)
  have hu (x : V) (hx : x ∈ {v} ∪ u.biUnion ends) : paint x = paint v := by
    rcases mem_union.mp hx with h0|h1
    · rw [mem_singleton.mp h0]
    obtain ⟨e,he,he'⟩ := mem_biUnion.mp h1
    exact (mem_filter.mp he).2 x he'
  have he : u = t := by
    by_contra hn
    obtain ⟨e,hg,x,hx,hx'⟩ := h u (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,hn⟩)
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hg
    refine h2 (mem_filter.mpr ⟨h1,?_⟩)
    intro y hy
    have he' : paint y = paint x :=
      Classical.byContradiction fun hne => hc e h1 ⟨y,hy,x,hx',hne⟩
    exact he'.trans (hu x hx)
  rwa [he] at hu

namespace Blocks
variable [DecidableEq H] [DecidableEq P] {A : Ports H P} {u : Finset H}
    (S : Blocks ends edge sig mask)

def joined (A : Ports H P) (u : Finset H) : Prop :=
  ∀ a ∈ u, ∀ b ∈ u, ∀ j ∈ A.asks a, j ∈ A.gives b →
    ∃ x ∈ S.sites a, x ∈ S.sites b

theorem crossing (ht : A.Complete u) (hc : S.joined A u) {a b : H}
    (ha : a ∈ u) (hb : b ∈ u) {x y : V} (hx : x ∈ S.sites a) (hy : y ∈ S.sites b)
    (hne : paint x ≠ paint y) : ∃ i ∈ u, ∃ e ∈ edge i, crosses ends paint e := by
  classical
  by_contra hn
  have same (i : H) (hi : i ∈ u) : ∀ j ∈ S.sites i, paint j = paint (S.anchor i) :=
    (S.attached i).monochrome (fun e he h => hn ⟨i,hi,e,he,h⟩)
  let w := u.filter (fun i => paint (S.anchor i) = paint x)
  have ha' : a ∈ w := mem_filter.mpr ⟨ha,(same a ha x hx).symm⟩
  have hb' : b ∉ w := by
    intro h
    exact hne ((mem_filter.mp h).2.symm.trans (same b hb y hy).symm)
  have hw : w ⊂ u := ⟨filter_subset _ _,fun e => hb' (e hb)⟩
  obtain ⟨i,hi,k,hk,j,hj,hj'⟩ := ht.connected _ hw ⟨a,ha'⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,h4⟩ := mem_sdiff.mp hk
  obtain ⟨z,hz,hz'⟩ := hc i h1 k h3 j hj hj'
  exact h4 (mem_filter.mpr ⟨h3,((same k h3 z hz').symm.trans (same i h1 z hz)).trans h2⟩)

end Blocks
end Monitoring.Frontier