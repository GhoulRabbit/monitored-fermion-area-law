import RowHistories

/-! Read the same spacetime geometry from the ordinary instrument.
The coefficients change, but the set of admissible tapes before
discarding zero terms is shared with the two-copy instrument. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Frame Twist Sector Clip
open scoped Classical
variable {I Ω : Type*} [DecidableEq I] {k n : ℕ}

def tape
    (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) :
    (n : ℕ) → Ledger (Tape k I n) (series (stage A U) n)
  | 0 => Ledger.slab (A 0) (U 0)
  | n+1 => (Ledger.slab (A (n+1)) (U (n+1))).compose (tape A U n)

variable {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {h : Tape k I n}

theorem up_eq (n : ℕ) (g : Tape k I n) :
    (tape A U n).up g = (Bond.tape Unit A U n).up g := by
  cases n <;> rfl

theorem entries_eq (n : ℕ) : (tape A U n).S = (Bond.tape Unit A U n).S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tape, Bond.tape]
    simp only [Ledger.compose, Histories.compose, ih, up_eq]
    rfl

theorem tape_mem (hh : h ∈ (tape A U n).live) : h ∈ (Bond.tape Unit A U n).S := by
  rw [← entries_eq]
  exact ((tape A U n).survive hh).1

theorem read_subset {j : ℕ} (hh : h ∈ (tape A U n).live) (hj : j ≤ n) :
    (read n h j).1.1 ⊆ A j :=
  (mem_choices.mp (mem_product.mp (Bond.read_mem (tape_mem hh) hj)).1).1

theorem read_live {j : ℕ} (hh : h ∈ (tape A U n).live) (hj : j ≤ n) :
    read n h j ∈ (Ledger.slab (A j) (U j)).live := by
  induction n with
  | zero =>
    have e : j = 0 := by omega
    subst j
    exact hh
  | succ n ih =>
    let B := Ledger.slab (A (n+1)) (U (n+1))
    let T := tape A U n
    obtain ⟨hm,ω,hn⟩ := (tape A U _).survive hh
    have ha := mem_product.mp (mem_filter.mp hm).1
    have hp : B.term h.1 ω * T.term h.2 ω ≠ 0 := by
      rw [Ledger.term_mul,if_pos (mem_filter.mp hm).2]
      exact hn
    by_cases he : j = n+1
    · subst j
      rw [read,if_pos rfl]
      exact mem_filter.mpr ⟨ha.1,ω,left_ne_zero_of_mul hp⟩
    rw [read,if_neg he]
    exact ih (mem_filter.mpr ⟨ha.2,ω,right_ne_zero_of_mul hp⟩) (by omega)

theorem slab_sign {K : (I → ℂ) → Ω → Mat k} {u : Finset I} {i : Face k I}
    (hf : ∀ j, Flip (atSite j) (fun e => decide (j ∈ ends e)) K)
    (hi : i ∈ (Ledger.slab u K).live) (j : Fin k) :
    Frontier.bit j i.2.1 = Frontier.bit j i.2.2 * Frontier.incidentSign ends j i.1.1 i.1.2 := by
  obtain ⟨_, ω, hw⟩ := (Ledger.slab u K).survive hi
  have he := selection (ω:=ω) (hf j) i.2.1 i.2.2 i.1.2 (nodup_toList i.1.1) hw
  rw [signOf, toList_toFinset] at he
  exact he

theorem balanced_of_live
    (hf : ∀ j x, Flip (atSite x) (fun e => decide (x ∈ ends e)) (U j))
    (hh : h ∈ (tape A U n).live) : balanced ends h := by
  intro j
  have hl := read_live hh (by omega : j.val ≤ n)
  have hs := (Ledger.slab (A j.val) (U j.val)).survive hl
  exact ⟨slab_sign (hf j.val) hl,(mem_choices.mp (mem_product.mp hs.1).1).2⟩

end Monitoring.Bond.Row
