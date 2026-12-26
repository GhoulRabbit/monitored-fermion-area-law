import BondInject

/-! Transport at adjacent cuts of an actual connected component.
Vertical labels agree on both sides of every occupied internal leg,
even if the set of visited cells changes. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation
open scoped Classical
variable {I : Type*} [DecidableEq I] [Fintype I] {k n : ℕ} {ends : I → Occ k}
    {h : Tape k I n} {c : Key n k I} {D : Occ k}

theorem successive (hj : joined h) (hc : c ∈ marks ends D h) (j i : Fin (n+1))
    (ht : j.val+1 = i.val) : (c.2 j).2.1 = (c.2 i).2.2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  let a := crown n x
  ext y
  change y ∈ (read n h j.val).2.1 ∩ sites (cluster ends h a) j.val ↔
    y ∈ (read n h i.val).2.2 ∩ sites (cluster ends h a) i.val
  rw [mem_inter,mem_inter,mem_sites,mem_sites]
  constructor
  · rintro ⟨hy,hs⟩
    have hs' : Step ends h (j,y) (i,y) := Or.inr (Or.inl ⟨rfl,ht,hy⟩)
    exact ⟨by rwa [hj j i ht],mem_cluster.mpr ((mem_cluster.mp hs).tail hs')⟩
  rintro ⟨hy,hs⟩
  have hs' : Step ends h (i,y) (j,y) := Or.inr (Or.inr ⟨rfl,ht,hy⟩)
  exact ⟨by rwa [← hj j i ht],mem_cluster.mpr ((mem_cluster.mp hs).tail hs')⟩

theorem layer_masks (hc : c ∈ marks ends D h) (j : Fin (n+1)) :
    (c.2 j).2.1 = sites c.1 j.val ∩ (read n h j.val).2.1 ∧
    (c.2 j).2.2 = sites c.1 j.val ∩ (read n h j.val).2.2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  exact ⟨inter_comm _ _,inter_comm _ _⟩

theorem layer_closed (hc : c ∈ marks ends D h) (j : Fin (n+1)) {e : I}
    (he : e ∈ (read n h j.val).1.1) {x : Fin k} (hx : x ∈ sites c.1 j.val)
    (hi : x ∈ ends e) : ends e ⊆ sites c.1 j.val := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc
  intro z hz
  have hstep : Step ends h (j,x) (j,z) := Or.inl ⟨rfl,e,he,hi,hz⟩
  exact mem_sites.mpr (mem_cluster.mpr ((mem_cluster.mp (mem_sites.mp hx)).tail hstep))

omit [Fintype I] [DecidableEq I] in
theorem layer_in {t : Finset (Key n k I)} (hc : c ∈ t) (j : Fin (n+1)) :
    sites c.1 j.val ⊆ sites (footprint t) j.val := by
  intro x hx
  exact mem_sites.mpr (mem_biUnion.mpr ⟨c,hc,mem_sites.mp hx⟩)

end Monitoring.Bond
