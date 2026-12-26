import RowBoard

/-! The two endpoints of a crossing are measured at level zero.
An integer potential of edge oscillation at most one supplies the
distance discount without any choice of a path in the history. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Frontier Search Search.Ports
open scoped Classical
variable {I : Type*} [DecidableEq I] [Fintype I] {m n N : ℕ}
    {ends : I → Occ (m+n)} {s : Finset (Key N (m+n) I)} {d : ℕ → ℕ}

def paint (m n : ℕ) (x : Fin (m+n)) : Bool := decide (x.val < m)

def Distances (m n : ℕ) (ends : I → Occ (m+n)) (d : ℕ → ℕ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, ∃ f : Fin (m+n) → ℕ,
    Nearest ends f ∧ f (i.castAdd n) + d i.val ≤ f (j.natAdd m)

omit [DecidableEq I] [Fintype I] in
theorem distance_zero (ends : I → Occ (m+n)) : Distances m n ends (fun _ => 0) :=
  fun _ _ => ⟨fun _ => 0, fun _ _ _ _ _ => Nat.zero_le _, le_rfl⟩

omit [DecidableEq I] [Fintype I] in
theorem distance_chain (hn : Nearest ends Fin.val) :
    Distances m n ends (fun i => m - i) := by
  intro i j
  refine ⟨Fin.val, hn, ?_⟩
  change i.val + (m-i.val) ≤ m + j.val
  omega

theorem closed {D : Occupied (ports ends N) (crossers m n s)}
    (hs : ∀ c ∈ crossers m n s, ∃ i, Describes ends c (D.parts c, i)) :
    Closed (board ends N) D (N+1) (paint m n) := by
  constructor
  · intro c hc
    obtain ⟨u, hu⟩ := hs c hc
    obtain ⟨_, x, y, he⟩ := mem_filter.mp hc
    have hx : x.castAdd n ∈ tip c := by rw [he]; exact mem_insert_self _ _
    have hy : y.natAdd m ∈ tip c := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨i, hi, hi0, hix⟩ := tip_block hu hx
    obtain ⟨j, hj, _, hjy⟩ := tip_block hu hy
    refine ⟨i, hi, j, hj, hi0, x.castAdd n, hix, y.natAdd m, hjy, ?_⟩
    have hx' : (x.castAdd n).val < m := x.isLt
    have hy' : ¬ (y.natAdd m).val < m := Nat.not_lt.mpr (Nat.le_add_right m _)
    unfold paint
    rw [decide_eq_true hx', decide_eq_false hy']
    decide
  · intro c hc i hi j hj b hb hg
    have h := adjacent hb hg
    exact ⟨b.1.2, h.1, h.2.1⟩
  · intro c hc i hi j hj b hb hg
    exact (adjacent hb hg).2.2
  intro c hc i hi
  exact Nat.lt_succ_of_le (Nat.sub_le N i.time.val)

theorem separation {D : Occupied (ports ends N) (crossers m n s)}
    (hs : ∀ c ∈ crossers m n s, ∃ i, Describes ends c (D.parts c, i))
    (hd : Distances m n ends d) :
    Separation (board ends N) D (fun c => d (source m c)) := by
  intro c hc
  obtain ⟨u, hu⟩ := hs c hc
  obtain ⟨_, x, y, he⟩ := mem_filter.mp hc
  have hx : x.castAdd n ∈ tip c := by rw [he]; exact mem_insert_self _ _
  have hy : y.natAdd m ∈ tip c := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨i, hi, _, hix⟩ := tip_block hu hx
  obtain ⟨j, hj, _, hjy⟩ := tip_block hu hy
  obtain ⟨f, hf, hdist⟩ := hd x y
  refine ⟨f, hf, i, hi, j, hj, x.castAdd n, hix, y.natAdd m, hjy, ?_⟩
  change f (x.castAdd n) + d (source m c) ≤ f (y.natAdd m)
  rwa [source_eq he]

end Monitoring.Bond.Row
