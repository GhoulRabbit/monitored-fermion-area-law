import Monitoring.DifferencePhase
import Monitoring.RecordValue
/-! The product of the local quarter-turns in the occupation basis. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def selectPart (R a c : Occ k) := (a \ R) ∪ (c ∩ R)

theorem select_diff (R a c : Occ k) :
    selectPart R a c ∆ selectPart R c a = a ∆ c := by
  ext i
  by_cases h : i ∈ R
  · simp [selectPart,mem_symmDiff,h,or_comm]
  · simp [selectPart,mem_symmDiff,h]

theorem select_step (R a c : Occ k) (j : Fin k) (h : j ∉ R) :
    selectPart R (selectPart {j} a c) (selectPart {j} c a) = selectPart (insert j R) a c := by
  ext i
  by_cases hj : i = j
  · subst i
    simp [selectPart,h]
  · simp [selectPart,hj]

def legPhase (s : Occ k) (j : Fin k) := if j ∈ s then bitPhase s j else 1

def rotateSites (R : Occ k) (X : Matrix (Occ k × J) (Occ k × J) ℂ) :
    Matrix (Occ k × J) (Occ k × J) ℂ := Matrix.of fun i j =>
  (∏ l ∈ R, legPhase (i.1 ∆ j.1) l) *
    X (selectPart R i.1 j.1, i.2) (selectPart R j.1 i.1, j.2)

theorem rotate_nil (X : Matrix (Occ k × J) (Occ k × J) ℂ) : rotateSites ∅ X = X := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [rotateSites,selectPart]

theorem rotate_step (R : Occ k) (j : Fin k) (h : j ∉ R)
    (X : Matrix (Occ k × J) (Occ k × J) ℂ) :
    rotateSites (insert j R) X = rotateSites {j} (rotateSites R X) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [rotateSites,Matrix.of_apply,prod_insert h,prod_singleton,select_diff,
    select_step R _ _ j h,mul_assoc]

theorem rotate_commute (i j : Fin k) (X : Matrix (Occ k × J) (Occ k × J) ℂ) :
    rotateSites {i} (rotateSites {j} X) = rotateSites {j} (rotateSites {i} X) := by
  by_cases h : i = j
  · rw [h]
  rw [← rotate_step _ _ (by simpa using h),← rotate_step _ _ (by simpa using Ne.symm h)]
  rw [Finset.pair_comm i j]

def twinned (M : Matrix (Occ k) J ℂ) : Matrix (Occ k × J) (Occ k × J) ℂ :=
  Matrix.of fun i j => M i.1 i.2 * M j.1 j.2

def evenState (q : J → Bool) (M : Matrix (Occ k) J ℂ) :=
  ∀ a b, M a b ≠ 0 → labelParity a = q b

theorem all_phases (s : Occ k) : (∏ i, legPhase s i) = totalPhase s.card := by
  unfold legPhase
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,phase_product]

variable [DecidableEq J] [Fintype J]

theorem physical_swap {q : J → Bool} {M : Matrix (Occ k) J ℂ} (h : evenState q M) :
    rotateSites univ (twinned M) = rotated labelParity q M := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have hd (s : Occ k) : s \ univ = ∅ := by ext; simp
  simp only [rotateSites,Matrix.of_apply,twinned,rotated,diagonal_mul,exchanged,
    selectPart,hd,inter_univ,empty_union,all_phases,phase_parity,twist]
  by_cases he : M c b = 0
  · simp [he]
  rw [h c b he]

theorem even_swap_value {q : J → Bool} {M : Matrix (Occ k) J ℂ} (h : evenState q M) :
    probabilityWeight M * Real.exp (recordHalf M) =
      schmidtSum (rotateSites univ (twinned M)) := by
  rw [physical_swap h,record_swap labelParity q]

end Monitoring
