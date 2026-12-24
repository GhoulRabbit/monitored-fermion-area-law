import Monitoring.SelectionGates
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! Splitting the occupation basis in a fixed order of the sites. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped symmDiff
variable {m n : ℕ}

def merge (m n : ℕ) : Occ m × Occ n ≃ Occ (m+n) :=
  Finset.sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr

theorem merge_left (a : Occ m) (b : Occ n) (i : Fin m) :
    Fin.castAdd n i ∈ merge m n (a,b) ↔ i ∈ a := by
  change Fin.castAdd n i ∈ (a.disjSum b).map finSumFinEquiv.toEmbedding ↔ _
  rw [mem_map_equiv,finSumFinEquiv_symm_apply_castAdd,inl_mem_disjSum]

theorem merge_right (a : Occ m) (b : Occ n) (j : Fin n) :
    Fin.natAdd m j ∈ merge m n (a,b) ↔ j ∈ b := by
  change Fin.natAdd m j ∈ (a.disjSum b).map finSumFinEquiv.toEmbedding ↔ _
  rw [mem_map_equiv,finSumFinEquiv_symm_apply_natAdd,inr_mem_disjSum]

theorem merge_card (a : Occ m) (b : Occ n) :
    (merge m n (a,b)).card = a.card + b.card := by
  change ((a.disjSum b).map finSumFinEquiv.toEmbedding).card = _
  rw [card_map,card_disjSum]

theorem merge_ext {x y : Occ (m+n)}
    (hl : ∀ i : Fin m, Fin.castAdd n i ∈ x ↔ Fin.castAdd n i ∈ y)
    (hr : ∀ j : Fin n, Fin.natAdd m j ∈ x ↔ Fin.natAdd m j ∈ y) :
    x = y := by
  ext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases i with
  | inl i => exact hl i
  | inr j => exact hr j

theorem toggle_left (a : Occ m) (b : Occ n) (i : Fin m) :
    merge m n (a,b) ∆ {Fin.castAdd n i} = merge m n (a ∆ {i},b) := by
  apply merge_ext
  · intro j
    simp only [mem_symmDiff,mem_singleton,merge_left]
    have e : Fin.castAdd n j = Fin.castAdd n i ↔ j = i := by simp [Fin.ext_iff]
    rw [e]
  · intro j
    have e : Fin.natAdd m j ≠ Fin.castAdd n i := by
      intro h
      have he : m + j.val = i.val := congrArg Fin.val h
      omega
    simp [mem_symmDiff,e,merge_right]

theorem toggle_right (a : Occ m) (b : Occ n) (i : Fin n) :
    merge m n (a,b) ∆ {Fin.natAdd m i} = merge m n (a,b ∆ {i}) := by
  apply merge_ext
  · intro j
    have e : Fin.castAdd n j ≠ Fin.natAdd m i := by
      intro h
      have he : j.val = m + i.val := congrArg Fin.val h
      omega
    simp [mem_symmDiff,e,merge_left]
  · intro j
    simp only [mem_symmDiff,mem_singleton,merge_right]
    have e : Fin.natAdd m j = Fin.natAdd m i ↔ j = i := by simp [Fin.ext_iff]
    rw [e]

theorem before_left (a : Occ m) (b : Occ n) (i : Fin m) :
    (merge m n (a,b)).filter (fun j => j < Fin.castAdd n i) =
      merge m n (a.filter (fun j => j < i),∅) := by
  apply merge_ext
  · intro j
    simp only [mem_filter,merge_left]
    have e : Fin.castAdd n j < Fin.castAdd n i ↔ j < i := by rfl
    rw [e]
  · intro j
    have e : ¬ Fin.natAdd m j < Fin.castAdd n i := by
      change ¬ m + j.val < i.val
      omega
    simp [mem_filter,e,merge_right]

theorem before_right (a : Occ m) (b : Occ n) (i : Fin n) :
    (merge m n (a,b)).filter (fun j => j < Fin.natAdd m i) =
      merge m n (a,b.filter (fun j => j < i)) := by
  apply merge_ext
  · intro j
    have e : Fin.castAdd n j < Fin.natAdd m i := by
      change j.val < m + i.val
      omega
    simp [mem_filter,e,merge_left]
  · intro j
    simp only [mem_filter,merge_right]
    have e : Fin.natAdd m j < Fin.natAdd m i ↔ j < i := by
      change m + j.val < m + i.val ↔ j.val < i.val
      exact Nat.add_lt_add_iff_left
    rw [e]

theorem amp_left (a : Occ m) (b : Occ n) (i : Fin m) (t : Bool) :
    amplitude (Fin.castAdd n i,t) (merge m n (a,b)) = amplitude (i,t) a := by
  simp [amplitude,jwSign,before_left,merge_card,siteSign,merge_left]

theorem amp_right (a : Occ m) (b : Occ n) (i : Fin n) (t : Bool) :
    amplitude (Fin.natAdd m i,t) (merge m n (a,b)) =
      (-1 : ℂ)^a.card * amplitude (i,t) b := by
  simp [amplitude,jwSign,before_right,merge_card,siteSign,merge_right,pow_add,mul_assoc]

end Monitoring.Clip
