import BondMultiBand

/-! Disjoint partition of the selected edges. Only a one-site
component needs an additional site charge, and the site is
determined by the tile itself. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Relation MeasureTheory Frontier
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g q : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I} {D : Occ k}

def solo (ends : I → Occ k) (D : Occ k) (F : Finset I) := D \ F.biUnion ends

theorem band_edges (hg : balanced ends g) (ht : t ⊆ marks ends D g) (j : Fin (n+1)) :
    (band hg t j).biUnion Tile.used =
      (read n g j.val).1.1 ∩ touched ends (sites (footprint t) j.val) := by
  ext e
  constructor
  · intro he
    obtain ⟨b,hb,he⟩ := mem_biUnion.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    obtain ⟨y,hy,he'⟩ := mem_touched.mp h₂
    refine mem_inter.mpr ⟨h₁,mem_touched.mpr ⟨y,?_,he'⟩⟩
    obtain ⟨c,hc,hx'⟩ := mem_biUnion.mp (mem_sites.mp hx)
    exact mem_sites.mpr (mem_biUnion.mpr ⟨c,hc,
      tile_cell hg (ht hc) (mem_image_of_mem (tileAt hg) hx') hy⟩)
  intro he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  obtain ⟨x,hx,he'⟩ := mem_touched.mp h₂
  exact mem_biUnion.mpr ⟨tileAt hg (j,x),mem_image_of_mem (fun z => tileAt hg (j,z)) hx,
    mem_inter.mpr ⟨h₁,mem_touched.mpr ⟨x,tile_start hg (j,x),he'⟩⟩⟩

theorem band_edge_disjoint (hg : balanced ends g) (t : Finset (Key n k I)) (j : Fin (n+1)) :
    (band hg t j : Set (Tile ends n)).PairwiseDisjoint Tile.used := by
  intro b hb c hc hne
  refine disjoint_left.mpr fun e he he' => hne ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc
  obtain ⟨z,hz,hz'⟩ := mem_touched.mp (mem_inter.mp he).2
  obtain ⟨w,hw,hw'⟩ := mem_touched.mp (mem_inter.mp he').2
  have hz'' : z ∈ (tileAt hg (j,y)).zone := patch_step hw (mem_inter.mp he').1 hw' hz'
  exact (tile_eq (a:=(j,x)) (b:=(j,z)) hg rfl hz).trans
    (tile_eq (a:=(j,y)) (b:=(j,z)) hg rfl hz'').symm

theorem band_sign (hg : balanced ends g) (ht : t ⊆ marks ends D g) (j : Fin (n+1))
    {b : Tile ends n} (hb : b ∈ band hg t j) {e : I} (he : e ∈ b.used) :
    e ∈ b.odd ↔ e ∈ (read n g j.val).1.2 ∩ touched ends (sites (footprint t) j.val) := by
  have hm : e ∈ (band hg t j).biUnion Tile.used := mem_biUnion.mpr ⟨b,hb,he⟩
  rw [band_edges hg ht j] at hm
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp hm).2⟩,
    fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp he).2⟩⟩

def sparse (b : Tile ends n) : Occ k := if b.used = ∅ then b.zone else ∅

theorem band_site_disjoint (hg : balanced ends g) (t : Finset (Key n k I)) (j : Fin (n+1)) :
    (band hg t j : Set (Tile ends n)).PairwiseDisjoint sparse := by
  intro b hb c hc hne
  refine disjoint_left.mpr fun z hz hz' => hne ?_
  have hs (b : Tile ends n) (hz : z ∈ sparse b) : z ∈ b.zone := by
    unfold sparse at hz
    split at hz
    · exact hz
    simp at hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc
  exact (tile_eq (a:=(j,x)) (b:=(j,z)) hg rfl (hs _ hz)).trans
    (tile_eq (a:=(j,y)) (b:=(j,z)) hg rfl (hs _ hz')).symm

end Monitoring.Bond