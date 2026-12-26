import BondComplete

/-! Recovering every marked component from its occupied blocks.
A block records both its masks, hence every edge sign and every
exterior port can be reconstructed at each of its cells. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation
open scoped Classical
variable {I : Type*} [DecidableEq I] [Fintype I] {k n : ℕ} {ends : I → Occ k}
    {h g : Tape k I n} {a b c d : Cell n k}
    {hb : balanced ends h} {gb : balanced ends g}

theorem pieces_read (he : pieces hb (cluster ends h c) = pieces gb (cluster ends g d))
    (ha : a ∈ cluster ends h c) :
    a ∈ cluster ends g d ∧ tileAt hb a = tileAt gb a := by
  have hm : tileAt hb a ∈ pieces gb (cluster ends g d) :=
    he ▸ (mem_image_of_mem (tileAt hb) ha : tileAt hb a ∈ pieces hb (cluster ends h c))
  obtain ⟨b,hb',eq⟩ := mem_image.mp hm
  have ht : b.1 = a.1 := congrArg Tile.time eq
  have hx : a.2 ∈ (tileAt gb b).zone := by rw [eq]; exact tile_start hb a
  exact ⟨tile_in gb hb' ht hx,eq.symm.trans (tile_eq gb ht hx)⟩

theorem pieces_injective (he : pieces hb (cluster ends h c) = pieces gb (cluster ends g d)) :
    key ends h (cluster ends h c) = key ends g (cluster ends g d) := by
  have hs : cluster ends h c = cluster ends g d :=
    Subset.antisymm (fun _ ha => (pieces_read he ha).1) (fun _ ha => (pieces_read he.symm ha).1)
  rw [← hs]
  exact key_iff.mpr (local_iff.mpr fun _ ha => tile_cellEq hb gb (pieces_read he ha).2)

theorem marks_hit {x : Fin k} (hb : balanced ends h) (hu : x ∈ (read n h n).2.1) :
    ∃ i ∈ pieces hb (cluster ends h (crown n x)),
      (crown n x,true) ∈ (ports ends n).gives i := by
  refine ⟨tileAt hb (crown n x),mem_image_of_mem _ (root_mem _ _ _),?_⟩
  rw [gives_iff]
  exact ⟨rfl,(tile_up hb _).mpr hu⟩

end Monitoring.Bond
