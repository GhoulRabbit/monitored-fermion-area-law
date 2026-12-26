import BondTape

/-! Exact multi-layer summation over a rectangular family of
constraints. The masks and the set of touched edges may change
from layer to layer. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {I J Ω : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}

def matchesAt (E : ℕ → Finset I) (D : ℕ → Occ k) (h g : Tape k I n) : Prop :=
  ∀ j ≤ n, reserved (E j) (D j) (read n h j) (read n g j)

theorem matches_succ (E : ℕ → Finset I) (D : ℕ → Occ k) (h g : Tape k I (n+1)) :
    matchesAt E D h g ↔ reserved (E (n+1)) (D (n+1)) h.1 g.1 ∧
      matchesAt (n:=n) E D h.2 g.2 := by
  constructor
  · intro hp
    constructor
    · simpa only [read,if_pos rfl] using hp (n+1) le_rfl
    intro j hj
    have hne : j ≠ n+1 := by omega
    simpa only [read,if_neg hne] using hp j (by omega)
  rintro ⟨hp,hq⟩ j hj
  by_cases he : j = n+1
  · subst j
    simpa only [read,if_pos rfl] using hp
  simpa only [read,if_neg he] using hq j (by omega)

theorem slab_group (A E : Finset I) (D : Occ k) (u : Face k I)
    (U : (I → ℂ) → Ω → Mat k)
    (hu : u ∈ (Histories.slab J A U).S) (ω : Ω) :
    (Histories.slab J A U).group (reserved E D u) ω = slice J A E D u U ω := by
  refine Eq.trans ?_ (slab_exterior A E D u U hu ω)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Histories.bucket,mem_filter]

theorem grid_exterior (E : ℕ → Finset I) (D : ℕ → Occ k)
    {h : Tape k I n} (hh : h ∈ (tape J A U n).S) (ω : Ω) :
    (tape J A U n).group (matchesAt E D h) ω =
      series (fun j => slice J (A j) (E j) (D j) (read n h j) (U j)) n ω := by
  induction n with
  | zero =>
    have he : matchesAt E D h = reserved (E 0) (D 0) (read 0 h 0) := by
      funext g
      apply propext
      simp [matchesAt,read]
    rw [he]
    exact slab_group (A 0) (E 0) (D 0) _ _ hh ω
  | succ n ih =>
    have ha := mem_product.mp (mem_filter.mp hh).1
    have he : matchesAt E D h = fun g : Tape k I (n+1) =>
        reserved (E (n+1)) (D (n+1)) h.1 g.1 ∧ matchesAt (n:=n) E D h.2 g.2 :=
      funext fun g => propext (matches_succ E D h g)
    rw [he,tape]
    refine (Histories.group_compose _ _ (reserved (E (n+1)) (D (n+1)) h.1)
      (matchesAt (n:=n) E D h.2) ω).trans ?_
    rw [slab_group _ _ _ _ _ ha.1,ih ha.2,series]
    simp only [read,if_pos rfl]
    congr 1
    suffices ∀ m ≤ n, series (fun j => slice J (A j) (E j) (D j) (read n h.2 j) (U j)) m ω =
      series (fun j => slice J (A j) (E j) (D j)
        (if j = n+1 then h.1 else read n h.2 j) (U j)) m ω from this n le_rfl
    intro m hm
    induction m with
    | zero => simp [series]
    | succ m im =>
      simp only [series,if_neg (by omega : m+1 ≠ n+1),im (by omega)]

end Monitoring.Bond
