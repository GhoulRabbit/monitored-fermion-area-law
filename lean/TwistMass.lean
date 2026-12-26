import TwistVacate

/-! A diagonal contraction can only gain relative weight after the marked
sites have been erased. The conclusion also covers zero singular values. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix Frame
variable {k : ℕ} {J : Type*}

def scaleRows (s : ℝ) (r : Box k) (X : Matrix (Occ k) J ℂ) : Matrix (Occ k) J ℂ :=
  Matrix.of fun a j => ((s * Clip.singularProduct r a : ℝ) : ℂ) * X a j

theorem scaled_vacant (s : ℝ) (r : Box k) (l : List (Fin k)) (X : Matrix (Occ k) J ℂ) :
    vacant l.toFinset (scaleRows s r (wipe l * X)) := by
  intro b j h
  exact wipe_vacant l X b j (right_ne_zero_of_mul h)

theorem smaller_product (r : Box k) (b a : Occ k) (h : b ⊆ a) :
    Clip.singularProduct r a ≤ Clip.singularProduct r b := by
  unfold Clip.singularProduct
  rw [← Finset.prod_sdiff h (f := fun i => (r i).val)]
  apply mul_le_of_le_one_left
  · exact Finset.prod_nonneg (fun i _ => (r i).property.1)
  · exact Finset.prod_le_one (fun i _ => (r i).property.1) (fun i _ => (r i).property.2)

variable [Fintype J]

theorem marked_le_erased (s : ℝ) (r : Box k) (l : List (Fin k)) (hl : l.Nodup)
    (X : Matrix (Occ k) J ℂ) :
    marked l.toFinset (scaleRows s r X) ≤
      probabilityWeight (scaleRows s r (wipe l * X)) := by
  let q := l.toFinset
  let S := Finset.univ.filter fun a : Occ k => q ⊆ a
  let F (a : Occ k) := a \ q
  let w (a : Occ k) := Clip.weight (fun j => scaleRows s r (wipe l * X) a j)
  have recover (a : Occ k) (ha : a ∈ S) : q ∪ F a = a := by
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp ha).2
  have hinj : Set.InjOn F (↑S : Set (Occ k)) := by
    intro a ha b hb e
    exact (recover a ha).symm.trans ((congrArg (fun z => q ∪ z) e).trans (recover b hb))
  rw [marked, ← Finset.sum_filter, Clip.weight_rows]
  refine le_trans ?_ (show ∑ b ∈ S.image F, w b ≤ ∑ b, w b from ?_)
  · rw [Finset.sum_image hinj]
    apply Finset.sum_le_sum
    intro a ha
    have hd : Disjoint q (F a) := by
      exact Finset.disjoint_left.mpr fun _ hi hb => (Finset.mem_sdiff.mp hb).2 hi
    have hw := wipe_weight l hl X (F a) hd
    rw [recover a ha] at hw
    simp only [w, scaleRows, Matrix.of_apply, Clip.weight_factor, hw, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by unfold Clip.weight; positivity)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (r i).property.1)
      (smaller_product r _ _ Finset.sdiff_subset) 2
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro b _ _
    unfold w Clip.weight
    positivity

end Monitoring.Twist
