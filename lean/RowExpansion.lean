import RowCatalog
import RowPrice

/-! One physical site chooses a unique component in each history that
contributes to a covariance entry. The grouped matrix can therefore be
used simultaneously for both Majoranas and for every opposite endpoint. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Twist Frame Clip Sector Components Covariance MeasureTheory
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] {m n N : ℕ}
    {ends : I → Occ (m+n)} {A : ℕ → Finset I}
    {U : ℕ → (I → ℂ) → Ω → Mat (m+n)}
    {g : Tape (m+n) I N}

theorem one_history (ends : I → Occ (m+n)) (i : Mode m) (j : Mode n)
    (Y : Matrix (Occ (m+n)) J ℂ) (ω : Ω) (hg : g ∈ (tape A U N).live) :
    let z := moment (left m n i) (drop (applyTwin ((tape A U N).term g ω) (density Y)))
      (right m n j)
    z = ∑ c ∈ selected (catalog ends A U N) i.1,
      if c ∈ marks ends univ g then z else 0 := by
  dsimp only
  by_cases he : (read N g N).2.1 = {i.1.castAdd n, j.1.natAdd m}
  · have hc := selected_contains (ends:=ends) hg he
    rw [sum_eq_single_of_mem _ hc, if_pos (member (by rw [he]; exact mem_insert_self _ _))]
    intro c hc' hne
    exact if_neg (fun h => hne (choice_unique hg h (selected_tip hc')))
  have hz : moment (left m n i) (drop (applyTwin ((tape A U N).term g ω) (density Y)))
      (right m n j) = 0 := by
    rw [Ledger.term, Matrix.mul_assoc, applyTwin_mul, up_eq, read_up]
    exact moment_zero (separate _ _) he _
  simp only [hz, ite_self, sum_const_zero]

theorem recordwise (ends : I → Occ (m+n)) (A : ℕ → Finset I)
    (U : ℕ → (I → ℂ) → Ω → Mat (m+n)) (N : ℕ)
    (Y : Matrix (Occ (m+n)) J ℂ) (i : Mode m) (j : Mode n) (ω : Ω) :
    let Z := series (stage A U) N ω * Y
    moment (left m n i) (Z * Zᴴ) (right m n j) =
      ∑ c ∈ selected (catalog ends A U N) i.1,
        moment (left m n i) (output ends A U Y c ω) (right m n j) := by
  dsimp only
  rw [density_action, (tape A U N).live_sum, moment_sum]
  simp only [output, grouped, moment_sum]
  simp only [sum_filter]
  rw [Finset.sum_comm (s:=selected (catalog ends A U N) i.1)]
  exact sum_congr rfl (fun _ hg => one_history ends i j Y ω hg)

theorem expand [MeasurableSpace Ω] (ξ : Measure Ω) (ends : I → Occ (m+n))
    (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat (m+n)) (N : ℕ)
    (Y : Matrix (Occ (m+n)) J ℂ) (i : Mode m) :
    rowExpansion ξ (fun ω => series (stage A U) N ω * Y) i
      (selected (catalog ends A U N) i.1) (output ends A U Y) :=
  Filter.Eventually.of_forall (fun ω j => recordwise ends A U N Y i j ω)

end Monitoring.Bond.Row
