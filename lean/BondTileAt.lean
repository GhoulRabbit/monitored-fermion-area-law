import BondTile

/-! Canonical block of each cell of a nonzero history. Entering a
horizontal component through any other vertex gives the same block. -/
noncomputable section
namespace Monitoring.Bond
open Finset Relation
open scoped Classical
variable {I : Type*} [DecidableEq I] [Fintype I] {k n : ℕ} {ends : I → Occ k}
    {h g : Tape k I n} {a b c : Cell n k}

def zoneAt (ends : I → Occ k) (h : Tape k I n) (a : Cell n k) :=
  patch ends (read n h a.1.val).1.1 a.2

def tileAt (hb : balanced ends h) (a : Cell n k) : Tile ends n := by
  let f := read n h a.1.val
  let D := zoneAt ends h a
  let E := touched ends D
  refine ⟨(a.1,D,trim E D f),⟨a.2,patch_reached _ _ _,patch_support _ _ _⟩,
    inter_subset_right,inter_subset_right,inter_subset_inter (hb a.1).2 (Subset.refl _),
    (hb a.1).1.trimmed D ?_⟩
  intro e he x hx
  obtain ⟨y,hy,h1⟩ := mem_touched.mp (mem_inter.mp he).2
  exact patch_step hy (mem_inter.mp he).1 h1 hx

theorem tile_start (hb : balanced ends h) (a : Cell n k) : a.2 ∈ (tileAt hb a).zone :=
  patch_start _ _ _

theorem tile_time (hb : balanced ends h) (a : Cell n k) : (tileAt hb a).time = a.1 := rfl

theorem tile_up (hb : balanced ends h) (a : Cell n k) :
    a.2 ∈ (tileAt hb a).up ↔ a.2 ∈ (read n h a.1.val).2.1 :=
  ⟨fun h => (mem_inter.mp h).1,fun h => mem_inter.mpr ⟨h,tile_start hb a⟩⟩

theorem tile_down (hb : balanced ends h) (a : Cell n k) :
    a.2 ∈ (tileAt hb a).down ↔ a.2 ∈ (read n h a.1.val).2.2 :=
  ⟨fun h => (mem_inter.mp h).1,fun h => mem_inter.mpr ⟨h,tile_start hb a⟩⟩

theorem tile_eq (hb : balanced ends h) (ht : a.1 = b.1) (hi : b.2 ∈ (tileAt hb a).zone) :
    tileAt hb a = tileAt hb b := by
  have hz : zoneAt ends h a = zoneAt ends h b := by
    unfold zoneAt
    rw [← ht]
    exact patch_eq hi
  apply Subtype.ext
  simp only [tileAt,hz,ht]

omit [DecidableEq I] [Fintype I] in
theorem along_step (ends : I → Occ k) (h : Tape k I n) (a : Cell n k)
    {x : Fin k} (hx : x ∈ zoneAt ends h a) :
    ReflTransGen (Step ends h) a (a.1,x) := by
  have hm := mem_patch.mp hx
  clear hx
  induction hm with
  | refl => exact .refl
  | tail _ hg ih => exact ih.tail (Or.inl ⟨rfl,hg⟩)

theorem tile_in (hb : balanced ends h) (ha : a ∈ cluster ends h c)
    (ht : a.1 = b.1) (hi : b.2 ∈ (tileAt hb a).zone) :
    b ∈ cluster ends h c := by
  have hr := (mem_cluster.mp ha).trans (along_step ends h a (x:=b.2) hi)
  rw [ht] at hr
  exact mem_cluster.mpr hr

theorem tile_cellEq (hb : balanced ends h) (gb : balanced ends g)
    (eq : tileAt hb a = tileAt gb a) : cellEq ends h g a := by
  refine ⟨fun e he => ?_,(tile_up gb a).symm.trans ?_,(tile_down gb a).symm.trans ?_⟩
  · have eu : (tileAt hb a).used = (tileAt gb a).used := congrArg Tile.used eq
    have es : (tileAt hb a).odd = (tileAt gb a).odd := congrArg Tile.odd eq
    have ht : e ∈ touched ends (zoneAt ends h a) :=
      mem_touched.mpr ⟨a.2,tile_start hb a,he⟩
    have ht' : e ∈ touched ends (zoneAt ends g a) :=
      mem_touched.mpr ⟨a.2,tile_start gb a,he⟩
    constructor
    · simpa only [Tile.used,Tile.face,tileAt,trim,mem_inter,ht,ht',and_true] using
        Finset.ext_iff.mp eu.symm e
    simpa only [Tile.odd,Tile.face,tileAt,trim,mem_inter,ht,ht',and_true] using
      Finset.ext_iff.mp es.symm e
  · rw [← eq,tile_up]
  rw [← eq,tile_down]

end Monitoring.Bond
