import RowLayer

/-! Sum the histories for one prescribed component. This is an identity
of operators before the initial state or the two endpoints are chosen. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {I Ω : Type*} [DecidableEq I] {k n : ℕ}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}

theorem slab_group (A E : Finset I) (D : Occ k) (u : Face k I)
    (U : (I → ℂ) → Ω → Mat k)
    (hu : u ∈ (Ledger.slab A U).S) (ω : Ω) :
    (Ledger.slab A U).group (reserved E D u) ω = slice A E D u U ω := by
  refine Eq.trans ?_ (slab_exterior A E D u U hu ω)
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Ledger.bucket,mem_filter]

theorem grid_exterior (E : ℕ → Finset I) (D : ℕ → Occ k)
    {h : Tape k I n} (hh : h ∈ (tape A U n).S) (ω : Ω) :
    (tape A U n).group (matchesAt E D h) ω =
      series (fun j => slice (A j) (E j) (D j) (read n h j) (U j)) n ω := by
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
    refine (Ledger.group_compose _ _ (reserved (E (n+1)) (D (n+1)) h.1)
      (matchesAt (n:=n) E D h.2) ω).trans ?_
    rw [slab_group _ _ _ _ _ ha.1,ih ha.2,series]
    simp only [read,if_pos rfl]
    congr 1
    suffices ∀ m ≤ n, series (fun j => slice (A j) (E j) (D j) (read n h.2 j) (U j)) m ω =
      series (fun j => slice (A j) (E j) (D j)
        (if j = n+1 then h.1 else read n h.2 j) (U j)) m ω from this n le_rfl
    intro m hm
    induction m with
    | zero => simp [series]
    | succ m im =>
      simp only [series,if_neg (by omega : m+1 ≠ n+1),im (by omega)]

variable [Fintype I] {ends : I → Occ k} {c : Key n k I} {g : Tape k I n}

def grouped (ends : I → Occ k) (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k)
    (c : Key n k I) (ω : Ω) :=
  ∑ i ∈ (tape A U n).live with c ∈ marks ends univ i, (tape A U n).term i ω

theorem grouped_eq (hg : g ∈ (tape A U n).live)
    (hc : c ∈ marks ends univ g) (ω : Ω) :
    grouped ends A U c ω = series (restricted ends A U c g) n ω := by
  have he := grid_exterior (fun j => touched ends (sites c.1 j)) (sites c.1)
    ((tape A U n).survive hg).1 ω
  rw [Ledger.group_live] at he
  refine Eq.trans ?_ he
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [mem_filter, marked_iff hc, sameOn, matchesAt]

end Monitoring.Bond.Row
