import BondTileAt

/-! Real vertical ports. A block requests exactly the opposite port
on the adjacent layer. Initial and final exterior legs make no request. -/
noncomputable section
namespace Monitoring.Bond
open Finset Frontier Search
open scoped Classical
variable {I : Type*} [DecidableEq I] {k n : ℕ} {ends : I → Occ k}

abbrev Port (n k : ℕ) := Cell n k × Bool

def ports (ends : I → Occ k) (n : ℕ) : Ports (Tile ends n) (Port n k) where
  gives b := univ.filter fun j => b.time = j.1.1 ∧ j.1.2 ∈ if j.2 then b.up else b.down
  asks b := univ.filter fun j =>
    if j.2 then j.1.1.val + 1 = b.time.val ∧ j.1.2 ∈ b.down
    else b.time.val + 1 = j.1.1.val ∧ j.1.2 ∈ b.up

theorem gives_iff {b : Tile ends n} {j : Port n k} :
    j ∈ (ports ends n).gives b ↔ b.time = j.1.1 ∧ j.1.2 ∈ if j.2 then b.up else b.down := by
  simp [ports]

theorem asks_iff {b : Tile ends n} {j : Port n k} :
    j ∈ (ports ends n).asks b ↔
      if j.2 then j.1.1.val + 1 = b.time.val ∧ j.1.2 ∈ b.down
      else b.time.val + 1 = j.1.1.val ∧ j.1.2 ∈ b.up := by
  simp [ports]

theorem feeds (ends : I → Occ k) (n : ℕ) : (Tile.board ends n).feeds (ports ends n) := by
  intro j
  refine ⟨j.1.2,j.1.1.val,j.2,?_⟩
  intro i hi
  obtain ⟨he,hu⟩ := gives_iff.mp hi
  exact ⟨congrArg Fin.val he,hu⟩

variable [Fintype I] {h : Tape k I n} {a b : Cell n k} {j : Port n k}

theorem gives_tile (hb : balanced ends h) (he : j ∈ (ports ends n).gives (tileAt hb a)) :
    tileAt hb a = tileAt hb j.1 := by
  obtain ⟨ht,hx⟩ := gives_iff.mp he
  apply tile_eq hb ht
  split at hx
  · exact (tileAt hb a).above hx
  exact (tileAt hb a).below hx

def joined (h : Tape k I n) : Prop :=
  ∀ j i : Fin (n+1), j.val+1 = i.val → (read n h i.val).2.2 = (read n h j.val).2.1

omit [Fintype I] in
theorem tape_joined {J Ω : Type*} [Fintype J] [DecidableEq J] {A : ℕ → Finset I}
    {U : ℕ → (I → ℂ) → Ω → Frame.Mat k}
    (hh : h ∈ (tape J A U n).S) : joined h := by
  intro j i ht
  rw [← ht]
  exact read_match hh (by omega)

theorem vertical_forward (hb : balanced ends h) (hj : joined h)
    (ht : a.1.val+1 = b.1.val) (hx : a.2 = b.2) (hu : a.2 ∈ (read n h a.1.val).2.1) :
    (b,false) ∈ (ports ends n).asks (tileAt hb a) ∧
    (b,false) ∈ (ports ends n).gives (tileAt hb b) := by
  rw [asks_iff,gives_iff]
  refine ⟨⟨ht,?_⟩,rfl,?_⟩
  · exact hx ▸ (tile_up hb a).mpr hu
  apply (tile_down hb b).mpr
  rw [hj _ _ ht,← hx]
  exact hu

theorem vertical_backward (hb : balanced ends h) (hj : joined h)
    (ht : b.1.val+1 = a.1.val) (hx : a.2 = b.2) (hd : a.2 ∈ (read n h a.1.val).2.2) :
    (b,true) ∈ (ports ends n).asks (tileAt hb a) ∧
    (b,true) ∈ (ports ends n).gives (tileAt hb b) := by
  rw [asks_iff,gives_iff]
  refine ⟨⟨ht,?_⟩,rfl,?_⟩
  · exact hx ▸ (tile_down hb a).mpr hd
  apply (tile_up hb b).mpr
  rw [← hj _ _ ht,← hx]
  exact hd

theorem tile_step (hb : balanced ends h) (hj : joined h) (hs : Step ends h a b) :
    tileAt hb a = tileAt hb b ∨
      ∃ j ∈ (ports ends n).asks (tileAt hb a), j ∈ (ports ends n).gives (tileAt hb b) := by
  rcases hs with ⟨ht,e,he,h1,h2⟩ | ⟨hx,ht,hu⟩ | ⟨hx,ht,hd⟩
  · exact Or.inl (tile_eq hb ht (patch_step (tile_start hb a) he h1 h2))
  · exact Or.inr ⟨(b,false),vertical_forward hb hj ht hx hu⟩
  exact Or.inr ⟨(b,true),vertical_backward hb hj ht hx hd⟩

end Monitoring.Bond
