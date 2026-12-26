import RowCatalog

/-! Count time backwards from the measured endpoints. This changes
the level used in the charge ledger, never the physical time index
used in the ordered instrument product. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Frame Frontier Search Search.Ports
open scoped Classical
variable {I : Type*} [DecidableEq I] {k N : ℕ} {ends : I → Occ k}
    {a b : Tile ends N} {j : Port N k}

def board (ends : I → Occ k) (N : ℕ) :
    Blocks ends (Tile.used (ends:=ends) (n:=N)) Tile.odd Tile.up := by
  let B := Tile.board ends N
  refine ⟨B.anchor, B.lower, fun i => N - i.time.val, B.attached, B.upper_in, B.lower_in,
    B.support, B.select, ?_⟩
  intro i j ht
  apply B.key i j
  change N - i.time.val = N - j.time.val at ht
  change i.time.val = j.time.val
  have hi := i.time.isLt
  have hj := j.time.isLt
  omega

theorem board_feeds (ends : I → Occ k) (N : ℕ) : (board ends N).feeds (ports ends N) := by
  intro j
  refine ⟨j.1.2, N - j.1.1.val, j.2, ?_⟩
  intro i hi
  obtain ⟨he, hu⟩ := gives_iff.mp hi
  exact ⟨congrArg (fun t : Fin (N+1) => N - t.val) he, hu⟩

theorem board_sites (i : Tile ends N) : (board ends N).sites i = i.zone := i.zone_eq.symm

theorem adjacent (ha : j ∈ (ports ends N).asks a) (hb : j ∈ (ports ends N).gives b) :
    j.1.2 ∈ (board ends N).sites a ∧ j.1.2 ∈ (board ends N).sites b ∧
    (board ends N).level b ≤ (board ends N).level a + 1 := by
  rw [board_sites, board_sites]
  obtain ⟨ht, hi⟩ := gives_iff.mp hb
  have hj := asks_iff.mp ha
  change _ ∧ _ ∧ N - b.time.val ≤ N - a.time.val + 1
  rw [ht]
  split at hj
  next h =>
    rw [if_pos h] at hi
    exact ⟨a.below hj.2, b.above hi, by omega⟩
  next h =>
    rw [if_neg h] at hi
    exact ⟨a.above hj.2, b.below hi, by omega⟩

variable [Fintype I] {c : Key N k I} {p : Finset (Tile ends N) × Fin k}

/-- Decode any final endpoint, even when the chosen representative of
the component was generated from a different site. -/
theorem tip_port (hd : Describes ends c p) {x : Fin k} (hx : x ∈ tip c) :
    ∃ b ∈ p.1, (crown N x, true) ∈ (ports ends N).gives b := by
  obtain ⟨g, hb, _, _, _, rfl, he⟩ := hd
  rw [he]
  change x ∈ (read N g N).2.1 ∩ sites (cluster ends g (crown N p.2)) (Fin.last N).val at hx
  obtain ⟨hu, hs⟩ := mem_inter.mp hx
  have hm : crown N x ∈ cluster ends g (crown N p.2) := mem_sites.mp hs
  exact ⟨_, mem_image_of_mem (tileAt hb) hm,
    gives_iff.mpr ⟨rfl, (tile_up hb (crown N x)).mpr hu⟩⟩

theorem tip_block (hd : Describes ends c p) {x : Fin k} (hx : x ∈ tip c) :
    ∃ b ∈ p.1, (board ends N).level b = 0 ∧ x ∈ (board ends N).sites b := by
  obtain ⟨b, hb, h⟩ := tip_port hd hx
  obtain ⟨ht, hu⟩ := gives_iff.mp h
  refine ⟨b, hb, ?_, ?_⟩
  · change N - b.time.val = 0
    rw [ht]
    exact Nat.sub_self N
  rw [board_sites]
  exact b.above hu

theorem cover_length (hd : Describes ends c p)
    (h : ∀ j : Fin (N+1), (c.2 j).2.2.Nonempty) : N+1 ≤ p.1.card := by
  have hs : (univ : Finset (Fin (N+1))) ⊆ p.1.image Tile.time := by
    intro j _
    obtain ⟨x, hx⟩ := h j
    have hcov := hd.cover j
    rw [cut_lower] at hcov
    obtain ⟨b, hb, _⟩ := mem_biUnion.mp (hcov hx)
    exact mem_image.mpr ⟨b, (mem_filter.mp hb).1, Fin.ext (mem_filter.mp hb).2⟩
  simpa using (card_le_card hs).trans card_image_le

variable [NeZero k]

def occupied (ends : I → Occ k) (s : Finset (Key N k I))
    (hs : ∀ c ∈ s, Describes ends c (decode ends c)) :
    Occupied (ports ends N) s :=
  ⟨fun c => (decode ends c).1, fun c hc => (hs c hc).complete,
    fun _ hc _ hd he => (hs _ hc).unique (hs _ hd) he⟩

end Monitoring.Bond.Row
