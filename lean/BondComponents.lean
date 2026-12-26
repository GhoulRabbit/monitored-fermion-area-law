import BondCover

/-! Exact two-copy expansion from the original switch matrices. The
list of components is generated from the nonzero terms, including
their actual horizontal support, signs and adjacent interface masks. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {l : List (Fin k)} {h : Tape k I n} {t : Finset (Key n k I)}

def catalog (J : Type*) [Fintype J] [DecidableEq J] (ends : I → Occ k)
    (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) (n : ℕ) (D : Occ k) :=
  (tape J A U n).live.biUnion (marks ends D)

theorem active_marks (ends : I → Occ k) (D : Occ k) (hh : h ∈ (tape J A U n).live) :
    (activeList (catalog J ends A U n D).toList (marks ends D h)).toFinset = marks ends D h := by
  ext c
  rw [active_mem]
  exact ⟨And.right,fun hc => ⟨mem_toList.mpr (mem_biUnion.mpr ⟨h,hh,hc⟩),hc⟩⟩

def components (J : Type*) [Fintype J] [DecidableEq J] (ends : I → Occ k)
    (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) (n : ℕ) (l : List (Fin k)) :
    Twist.Expansion (Key n k I) (Tape k I n) J (series (stage A U) n) l := by
  refine (tape J A U n).expansion l (finalSites l.toFinset)
    (catalog J ends A U n l.toFinset).toList (marks ends l.toFinset) (nodup_toList _) ?_ ?_
  · intro h hh
    rw [active_marks ends _ hh]
    exact marks_disjoint ends _ ((tape J A U n).survive hh).1
  intro h hh
  rw [active_marks ends _ hh,union_marks,read_up]

theorem family_iff :
    t ∈ supported (components J ends A U n l).L (components J ends A U n l).S
      (components J ends A U n l).p ↔
        ∃ h ∈ (tape J A U n).live, t ⊆ marks ends l.toFinset h := by
  rw [supported,mem_biUnion]
  change (∃ h ∈ (tape J A U n).live, t ∈
    (activeList (catalog J ends A U n l.toFinset).toList (marks ends l.toFinset h)).toFinset.powerset) ↔ _
  exact ⟨fun ⟨h,hh,ht⟩ => ⟨h,hh,by rwa [mem_powerset,active_marks ends _ hh] at ht⟩,
    fun ⟨h,hh,ht⟩ => ⟨h,hh,by rwa [mem_powerset,active_marks ends _ hh]⟩⟩

end Monitoring.Bond
