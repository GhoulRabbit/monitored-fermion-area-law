import BondPatch
import BondTapeLaw
import SearchColumns

/-! The finite type of possible occupied block labels, with no choice
of a root stored. Its natural ports are the signed upper and lower
odd sites at the specified layer. -/
noncomputable section
namespace Monitoring.Bond
open Finset Frontier Search
open scoped Classical
variable {I : Type*} [DecidableEq I] {k n : ℕ} {ends : I → Occ k}

abbrev Piece (n k : ℕ) (I : Type*) := Fin (n+1) × Occ k × Face k I

def valid (ends : I → Occ k) (p : Piece n k I) : Prop :=
  (∃ x, Reached ends {x} p.2.2.1.1 ∧ p.2.1 = {x} ∪ p.2.2.1.1.biUnion ends) ∧
  p.2.2.2.1 ⊆ p.2.1 ∧ p.2.2.2.2 ⊆ p.2.1 ∧ p.2.2.1.2 ⊆ p.2.2.1.1 ∧ Law ends p.2.2

abbrev Tile (ends : I → Occ k) (n : ℕ) := {p : Piece n k I // valid ends p}

namespace Tile
variable (b : Tile ends n)

def time := b.val.1
def zone := b.val.2.1
def face := b.val.2.2
def used := b.face.1.1
def odd := b.face.1.2
def up := b.face.2.1
def down := b.face.2.2

def origin : Fin k := Classical.choose b.property.1

theorem reaches : Reached ends {b.origin} b.used := (Classical.choose_spec b.property.1).1
theorem zone_eq : b.zone = {b.origin} ∪ b.used.biUnion ends := (Classical.choose_spec b.property.1).2
theorem above : b.up ⊆ b.zone := b.property.2.1
theorem below : b.down ⊆ b.zone := b.property.2.2.1
theorem signs : b.odd ⊆ b.used := b.property.2.2.2.1
theorem law : Law ends b.face := b.property.2.2.2.2

def board (ends : I → Occ k) (n : ℕ) :
    Blocks ends (Tile.used (ends:=ends) (n:=n)) Tile.odd Tile.up := by
  refine ⟨origin,down,fun b => b.time.val,reaches,?_,?_,signs,law,?_⟩
  · intro i
    rw [← i.zone_eq]
    exact i.above
  · intro i
    rw [← i.zone_eq]
    exact i.below
  intro i j ht he hs hu ha
  have hz : i.zone = j.zone := by
    rw [i.zone_eq,j.zone_eq]
    by_cases h : i.used = ∅
    · rw [ha h,he]
    rw [i.reaches.same_support h,j.reaches.same_support (he ▸ h),he]
  exact Subtype.ext (Prod.ext (Fin.ext ht) (Prod.ext hz (i.law.unique j.law he hs hu)))

def blank (ends : I → Occ k) (n : ℕ) (x : Fin k) : Tile ends n := by
  refine ⟨(0,{x},(∅,∅),∅,∅),?_⟩
  refine ⟨⟨x,?_,by simp⟩,empty_subset _,empty_subset _,empty_subset _,?_⟩
  · intro u hu
    exact False.elim (hu.2 (empty_subset _))
  intro y
  simp [incidentSign]

instance [NeZero k] : Inhabited (Tile ends n) := ⟨blank ends n 0⟩

end Tile

end Monitoring.Bond
