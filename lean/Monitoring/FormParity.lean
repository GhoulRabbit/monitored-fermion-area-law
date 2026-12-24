import Monitoring.FormGram

/-! The grading changes the sign of each Majorana operator. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
open scoped symmDiff
variable {k : ℕ}

def occupationParity (k : ℕ) : Mat k :=
  diagonal fun a => (-1 : ℂ)^a.card

theorem occupationParity_sq : occupationParity k * occupationParity k = 1 := by
  rw [occupationParity,diagonal_mul_diagonal]
  simp [← mul_pow]

theorem flip_length (a : Occ k) (j : Fin k) :
    (-1 : ℂ)^(a ∆ {j}).card = -(-1 : ℂ)^a.card := by
  by_cases h : j ∈ a
  · have hj : a ∆ {j} = a.erase j := by
      ext i
      by_cases hi : i = j <;> simp [mem_symmDiff,hi,h]
    have hc : (a.erase j).card + 1 = a.card := card_erase_add_one h
    rw [hj]
    calc
      _ = -(-1 : ℂ)^((a.erase j).card + 1) := by simp [pow_succ]
      _ = _ := by rw [hc]
  have hj : a ∆ {j} = insert j a := by
    ext i
    by_cases hi : i = j <;> simp [mem_symmDiff,hi,h]
  simp [hj,h,pow_succ]

theorem parity_cross (j : Mode k) :
    occupationParity k * chainMajorana j = -(chainMajorana j * occupationParity k) := by
  ext a b
  rw [occupationParity,diagonal_mul,neg_apply,mul_diagonal,majorana_entry]
  by_cases he : b = a ∆ {j.1}
  · subst b
    simp [flip_length,mul_comm]
  simp [he]

theorem cliff_square {W : Mode k → Mat k} (hw : majoranaRelations W) (j : Mode k) :
    W j * W j = 1 := by
  have h := hw j j
  rw [if_pos rfl] at h
  ext a b
  have hh := congrArg (fun M : Mat k => M a b) h
  simp only [add_apply] at hh
  linear_combination hh / 2

theorem cliff_cross {W : Mode k → Mat k} (hw : majoranaRelations W) {i j : Mode k}
    (h : j ≠ i) : W i * W j = -(W j * W i) := by
  apply eq_neg_of_add_eq_zero_left
  rw [hw i j,if_neg h]

end Monitoring.Frame
