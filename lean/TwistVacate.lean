import TwistCompare
import FormCreation
import ClipRatio

/-! Erase the marked sites before applying a diagonal contraction. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame
variable {k : ℕ} {J : Type*}

theorem lower_entry (i : Fin k) (X : Matrix (Occ k) J ℂ) (a : Occ k) (j : J) :
    ((createSite i)ᴴ * X) a j =
      if i ∈ a then 0 else jwSign i (insert i a) * X (insert i a) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (insert i a)]
  · by_cases h : i ∈ a
    · have hne : a ≠ (insert i a).erase i := by
        intro e
        have ht : i ∈ (insert i a).erase i := e ▸ h
        exact (Finset.mem_erase.mp ht).1 rfl
      simp only [conjTranspose_apply, createSite, Matrix.of_apply, hne, and_false,
        if_false, star_zero, zero_mul, if_pos h]
    · simp [conjTranspose_apply, createSite, h, jw_star]
  · intro b _ hb
    have hn : ¬ (i ∈ b ∧ a = b.erase i) := by
      rintro ⟨hi, ha⟩
      exact hb (by rw [ha, insert_erase hi])
    simp only [conjTranspose_apply, createSite, Matrix.of_apply, if_neg hn, star_zero, zero_mul]
  · simp

def wipe : List (Fin k) → Mat k
  | [] => 1
  | i :: l => (createSite i)ᴴ * wipe l

theorem wipe_vacant (l : List (Fin k)) (X : Matrix (Occ k) J ℂ) :
    vacant l.toFinset (wipe l * X) := by
  induction l with
  | nil =>
    intro a j _
    simp
  | cons i l ih =>
    intro a j hj
    rw [wipe, Matrix.mul_assoc, lower_entry] at hj
    split_ifs at hj with hi
    · exact (hj rfl).elim
    have h' : (wipe l * X) (insert i a) j ≠ 0 := right_ne_zero_of_mul hj
    rw [List.toFinset_cons, Finset.disjoint_insert_left]
    exact ⟨hi, (ih _ _ h').mono_right (Finset.subset_insert _ _)⟩

variable [Fintype J]

theorem wipe_weight (l : List (Fin k)) (hl : l.Nodup) (X : Matrix (Occ k) J ℂ)
    (a : Occ k) (ha : Disjoint l.toFinset a) :
    Clip.weight (fun j => (wipe l * X) a j) =
      Clip.weight (fun j => X (l.toFinset ∪ a) j) := by
  induction l generalizing a with
  | nil => simp [wipe]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.disjoint_insert_left] at ha
    have ha' : Disjoint l.toFinset (insert i a) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨by simpa using hl.1, ha.2⟩
    rw [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert, ← ih hl.2 _ ha']
    simp [wipe, Matrix.mul_assoc, lower_entry, ha.1, Clip.weight, jwSign, norm_mul]

end Monitoring.Twist
