import BondMultiTiles

/-! At fixed time a selected key family contributes the distinct
tiles of its footprint, with no multiplicity even when a tile
meets several odd legs. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Relation MeasureTheory Frontier
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g q : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I} {D : Occ k}

def band (hg : balanced ends g) (t : Finset (Key n k I)) (j : Fin (n+1)) :=
  (sites (footprint t) j.val).image fun x => tileAt hg (j,x)

theorem band_eq (hg : balanced ends g) (t : Finset (Key n k I)) (j : Fin (n+1)) :
    band hg t j = t.biUnion (fun c => (pieces hg c.1).filter (fun b => b.time.val = j.val)) := by
  ext b
  constructor
  · intro hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨c,hc,ha⟩ := mem_biUnion.mp (mem_sites.mp hx)
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_image_of_mem _ ha,rfl⟩⟩
  intro hb
  obtain ⟨c,hc,hb⟩ := mem_biUnion.mp hb
  obtain ⟨hp,he⟩ := mem_filter.mp hb
  obtain ⟨⟨j',x⟩,hx,rfl⟩ := mem_image.mp hp
  have h : j' = j := Fin.ext he
  subst j'
  exact mem_image.mpr ⟨x,mem_sites.mpr (mem_biUnion.mpr ⟨c,hc,hx⟩),rfl⟩

theorem tile_cell (hg : balanced ends g) (hc : c ∈ marks ends D g)
    {b : Tile ends n} (hb : b ∈ pieces hg c.1) {x : Fin k} (hx : x ∈ b.zone) :
    (b.time,x) ∈ c.1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  obtain ⟨v,_,rfl⟩ := mem_image.mp hc
  exact tile_in hg ha rfl hx

theorem band_disjoint (hg : balanced ends g) (hh : g ∈ (tape J A U n).S)
    (ht : t ⊆ marks ends D g) (j : Fin (n+1)) :
    (t : Set (Key n k I)).PairwiseDisjoint
      (fun c => (pieces hg c.1).filter (fun b => b.time.val = j.val)) := by
  intro c hc d hd hn
  refine disjoint_left.mpr fun b hb hb' => ?_
  have ho : b.origin ∈ b.zone := by simp [b.zone_eq]
  exact disjoint_left.mp (support_disjoint ends D hh (ht hc) (ht hd) hn)
    (tile_cell hg (ht hc) (mem_filter.mp hb).1 ho)
    (tile_cell hg (ht hd) (mem_filter.mp hb').1 ho)

theorem layer_band [NeZero k] (hg : balanced ends g) (hh : g ∈ (tape J A U n).S)
    (ht : t ⊆ marks ends D g) (j : Fin (n+1)) (x h ν a : ℝ) :
    layerCharge ends x h ν a t j.val =
      ∏ b ∈ band hg t j, localCharge Tile.used Tile.odd x h ν a b := by
  rw [band_eq,prod_biUnion (band_disjoint hg hh ht j)]
  refine prod_congr rfl fun c hc => ?_
  rw [decode_actual hh (ht hc) hg]

end Monitoring.Bond