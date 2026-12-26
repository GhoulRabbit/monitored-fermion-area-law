import BondComponents

/-! An unmarked exterior in the exact two-copy expansion is already
the ordered product of the partially projected signed physical
matrices. The formula holds simultaneously for every input matrix. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {l : List (Fin k)} {h : Tape k I n} {t : Finset (Key n k I)}

def restricted (J : Type*) [Fintype J] [DecidableEq J] (ends : I → Occ k)
    (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k)
    (t : Finset (Key n k I)) (h : Tape k I n) (j : ℕ) :=
  slice J (A j) (touched ends (sites (footprint t) j)) (sites (footprint t) j)
    (read n h j) (U j)

theorem exterior_product (hh : h ∈ (tape J A U n).live) (ht : t ⊆ marks ends l.toFinset h)
    (X : Twin k J) (ω : Ω) :
    (components J ends A U n l).exterior X t ω =
      applyTwin (series (restricted J ends A U t h) n ω) X := by
  have he := grid_exterior (fun j => touched ends (sites (footprint t) j))
    (sites (footprint t)) ((tape J A U n).survive hh).1 ω
  rw [Histories.group_live] at he
  unfold Expansion.exterior
  refine congrArg (fun M => applyTwin M X) (Eq.trans ?_ he)
  refine sum_congr ?_ ?_
  · change ((tape J A U n).live.filter (fun g => t ⊆ marks ends l.toFinset g)) = _
    ext g
    simp only [mem_filter,same_family ht,sameOn]
  intro i _
  change sector J ((tape J A U n).up i) *
    ((tape J A U n).map i ω * sector J ((tape J A U n).down i)) = _
  rw [Histories.term,Matrix.mul_assoc]

end Monitoring.Bond
