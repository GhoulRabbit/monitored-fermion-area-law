import BondSlabExterior
import BondJoined

/-! A finite grid with layers numbered 0 through n in physical time.
At every cut, adjacent masks are joined by the matrix product. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
universe u
variable {I : Type u} {J Ω : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}

def Tape (k : ℕ) (I : Type u) : ℕ → Type u
  | 0 => Face k I
  | n+1 => Face k I × Tape k I n

def read : (n : ℕ) → Tape k I n → ℕ → Face k I
  | 0, h, _ => h
  | n+1, h, j => if j = n+1 then h.1 else read n h.2 j

def stage (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) (n : ℕ) (ω : Ω) :=
  U n (activate (A n)) ω

def series {D : Type*} [Mul D] (f : ℕ → Ω → D) : ℕ → Ω → D
  | 0 => f 0
  | n+1 => fun ω => f (n+1) ω * series f n ω

def tape (J : Type*) [DecidableEq J] [Fintype J]
    (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) :
    (n : ℕ) → Histories J (Tape k I n) (series (stage A U) n)
  | 0 => Histories.slab J (A 0) (U 0)
  | n+1 => (Histories.slab J (A (n+1)) (U (n+1))).compose (tape J A U n)

variable {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}

theorem read_mem {n j : ℕ} {h : Tape k I n} (hh : h ∈ (tape J A U n).S)
    (hj : j ≤ n) : read n h j ∈ (Histories.slab J (A j) (U j)).S := by
  induction n with
  | zero =>
    have he : j = 0 := by omega
    subst j
    exact hh
  | succ n ih =>
    have ha := mem_product.mp (mem_filter.mp hh).1
    rw [read]
    split
    next he =>
      subst j
      exact ha.1
    next he =>
      exact ih ha.2 (by omega)

theorem read_up (n : ℕ) (h : Tape k I n) :
    (tape J A U n).up h = (read n h n).2.1 := by
  cases n with
  | zero => rfl
  | succ n => rw [read,if_pos rfl]; rfl

theorem read_down (n : ℕ) (h : Tape k I n) :
    (tape J A U n).down h = (read n h 0).2.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read,if_neg (Nat.zero_ne_add_one _)]
    exact ih h.2

theorem read_match {n j : ℕ} {h : Tape k I n} (hh : h ∈ (tape J A U n).S)
    (hj : j < n) : (read n h (j+1)).2.2 = (read n h j).2.1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha := mem_product.mp (mem_filter.mp hh).1
    simp only [read,if_neg (Nat.ne_of_lt hj)]
    split
    next he =>
      have he' : j = n := by omega
      subst j
      exact (mem_filter.mp hh).2.trans (read_up (J:=J) (A:=A) (U:=U) n h.2)
    next he => exact ih ha.2 (by omega)

end Monitoring.Bond
