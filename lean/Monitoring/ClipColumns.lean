import Monitoring.ClipUnit

/-! Removing the least occupied site avoids a Jordan-Wigner phase. The
normal-form change of basis transports the operation to a genuine split. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame
open scoped symmDiff
variable {k m n : ℕ}

abbrev Oriented (k : ℕ) := ↥(frames (chainMajorana (k := k)))

def matrixOf (P : Oriented k) : Mat k := Matrix.of P.val.1

theorem unitOf (P : Oriented k) : matrixOf P * (matrixOf P)ᴴ = 1 :=
  P.property.1.1

theorem transport_column (P : Oriented k) (u : Mode k) :
    matrixOf P * chainMajorana u = realLin (P.val.2 u) * matrixOf P := by
  have e : matrixOf P * chainMajorana u * (matrixOf P)ᴴ = realLin (P.val.2 u) :=
    (P.property.2 u).trans (mix_linear P.val.2 u)
  rw [← e,Matrix.mul_assoc _ (matrixOf P)ᴴ,Matrix.mul_eq_one_comm.mp (unitOf P),Matrix.mul_one]

theorem erase_entry (U : Mat k) {I : Occ k} (hi : I.Nonempty) (a : Occ k) :
    (U * chainMajorana (I.min' hi,false)) a (I.erase (I.min' hi)) = U a I := by
  let i := I.min' hi
  have h : i ∈ I := min'_mem I hi
  have ei : I ∆ {i} = I.erase i := by
    ext j
    by_cases e : j = i <;> simp [mem_symmDiff,h,e]
  have ef : I.filter (fun j => j < i) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro j hj
    exact not_lt.mpr (min'_le I j hj)
  have es : amplitude (i,false) I = 1 := by simp [amplitude,jwSign,ef]
  change (U * chainMajorana (i,false)) a (I.erase i) = _
  rw [mul_apply,sum_eq_single I]
  · rw [majorana_entry,if_pos ei.symm,es,mul_one]
  · intro J _ hJ
    have ne : I.erase i ≠ J ∆ {i} := by
      intro e
      apply hJ
      have hh := congrArg (fun T : Occ k => T ∆ {i}) (ei.trans e)
      simpa using hh.symm
    rw [majorana_entry,if_neg ne,mul_zero]
  · simp

theorem column_steps (m n : ℕ) (P : Oriented (m+n)) (I : Occ (m+n)) :
    ∃ xs : List (Split (Occ m) (Occ n)), xs.length = I.card ∧
      slab m n (matrixOf P) I = evolve (slab m n (matrixOf P) ∅) xs := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with he|hi
    · subst I
      exact ⟨[],by simp,rfl⟩
    let i := I.min' hi
    let v := P.val.2 (i,false)
    have h : i ∈ I := min'_mem I hi
    obtain ⟨xs,hx,ex⟩ := ih (I.erase i) (erase_ssubset h)
    have hv : mass v = 1 := mass_frame P.property.1.2 _
    refine ⟨of_mode m n v hv :: xs,?_,?_⟩
    · rw [List.length_cons,hx,card_erase_add_one h]
    rw [evolve,← ex]
    change _ = realLin (first m n v) * slab m n (matrixOf P) (I.erase i) +
      occupationParity m * (slab m n (matrixOf P) (I.erase i) * (realLin (second m n v))ᵀ)
    rw [← real_slab]
    unfold v
    rw [← transport_column]
    ext a b
    exact (erase_entry (matrixOf P) hi (merge m n (a,b))).symm

end Monitoring.Clip
