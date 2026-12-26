import RefineGaussianGate
import RefineVariation

/-! # Mixed spectral moments in different eigenbases -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {U V : Mat k} {p q : Ω → Occ k → ℂ}

theorem rotate_mixed_entry (U V : Mat k) (p q : Occ k → ℂ) (i j : Occ k) :
    ((Bond.rotate U p)ᴴ * Bond.rotate V q) i j =
      ∑ b, ∑ a, (U i a * star (V j b)) *
        ((Uᴴ * V) a b * (star (p a) * q b)) := by
  have he : (Bond.rotate U p)ᴴ * Bond.rotate V q =
      U * diagonal (fun a => star (p a)) * (Uᴴ * V) * diagonal q * Vᴴ := by
    simp only [Bond.rotate,conjTranspose_mul,conjTranspose_conjTranspose,diagonal_conjTranspose,
      Matrix.mul_assoc]
    rfl
  rw [he,Matrix.mul_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Matrix.mul_apply,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_diagonal]
  ring

theorem mixed_integral (U V : Mat k)
    (h : ∀ a b, Integrable (fun ω => star (p ω a) * q ω b) ξ) (i j : Occ k) :
    cross ξ (fun ω => Bond.rotate U (p ω)) (fun ω => Bond.rotate V (q ω)) i j =
      ∑ b, ∑ a, (U i a * star (V j b)) *
        ((Uᴴ * V) a b * (∫ ω, star (p ω a) * q ω b ∂ξ)) := by
  have hi (b a : Occ k) :=
    ((h a b).const_mul ((Uᴴ * V) a b)).const_mul (U i a * star (V j b))
  simp_rw [cross_apply,rotate_mixed_entry]
  rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ (fun a _ => hi b a))]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finset_sum _ (fun a _ => hi b a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_const_mul,integral_const_mul]

theorem unit_entry (hu : U * Uᴴ = 1) (i j : Occ k) : ‖U i j‖ ≤ 1 := by
  have hh := (single_le_sum (f:=fun a => ‖U i a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ j)).trans_eq (row_norm hu i)
  nlinarith only [hh,sq_nonneg (‖U i j‖-1)]

set_option maxHeartbeats 540000 in
theorem paired_rotations (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1)
    (hp : Sector.complete ξ (fun ω => Bond.rotate U (p ω)))
    (hq : Sector.complete ξ (fun ω => Bond.rotate V (q ω)))
    (h : ∀ a b, Integrable (fun ω => star (p ω a) * q ω b) ξ)
    (hm : ∀ a b, ‖(Uᴴ * V) a b‖ * ‖(∫ ω, star (p ω a) * q ω b ∂ξ) - 1‖ ≤ e) :
    Paired ξ (fun ω => Bond.rotate U (p ω)) (fun ω => Bond.rotate V (q ω)) (dim k ^ 2 * e) := by
  refine ⟨hp,hq,fun i j => ?_⟩
  have h0 := rotate_mixed_entry U V (fun _ => 1) (fun _ => 1) i j
  simp only [Bond.rotate,diagonal_one,Matrix.mul_one,hu,hv,conjTranspose_one,star_one,
    one_mul,mul_one] at h0
  rw [mixed_integral U V h,h0,← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Occ k, ∑ _ : Occ k, e := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [← mul_sub,← mul_sub_one,norm_mul,norm_mul,norm_star,norm_mul]
      apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_one₀ (unit_entry hu i a) (norm_nonneg _) (unit_entry hv j b))).trans
      exact hm a b
    _ = _ := by simp [dim,sq,mul_assoc]

end Monitoring.Refine
