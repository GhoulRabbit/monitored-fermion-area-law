import RefineAlmostBase

/-! # Multiplicative propagation of independent Itô errors. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ : Measure Ω}
    {K L : Ω → Mat k} {e d : ℝ}

variable {Λ : Type*} [MeasurableSpace Λ] {η : Measure Λ} {X Y : Λ → Mat k}
    


variable [SFinite ξ] [SFinite η]

theorem defect_product (hk : square ξ K) (hl : square ξ L) (hx : square η X) (hy : square η Y)
    (hb : ∀ i j, ‖cross ξ K K i j - (1:Mat k) i j‖ ≤ e)
    (hc : ∀ i j, ‖cross ξ L L i j - (1:Mat k) i j‖ ≤ e)
    (hkl : ∀ i j, ‖cross ξ K L i j - (1:Mat k) i j‖ ≤ e)
    (hxy : ∀ i j, ‖cross η X Y i j - (1:Mat k) i j‖ ≤ d) (i j : Occ k) :
    ‖cross (ξ.prod η) (fun p => X p.2 * K p.1) (fun p => Y p.2 * L p.1) i j - (1:Mat k) i j‖
      ≤ e + (1+e) * (dim k ^ 2 * d) := by
  rw [← sub_add_sub_cancel _ (cross ξ K L i j),add_comm e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hkl i j))
  rw [cross_two_sq hk hl hx hy,cross_identity_sq hk hl,← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Occ k, ∑ _ : Occ k, (1+e)*d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (weight_limit hk hl hb hc r s i j) (hxy r s)
        (norm_nonneg _) ((norm_nonneg _).trans (weight_limit hk hl hb hc r s i j))
    _ = (1+e) * (dim k ^ 2 * d) := by simp [dim]; ring

theorem AlmostPaired.prod (h : AlmostPaired ξ K L e) (a : AlmostPaired η X Y d) :
    AlmostPaired (ξ.prod η) (fun p => X p.2 * K p.1) (fun p => Y p.2 * L p.1)
      (e + (1+e) * (dim k ^ 2 * d)) := by
  refine ⟨complete_prod h.left a.left,
    (a.right.precompose measurable_snd).product (h.right.precompose measurable_fst),
    square_two h.sq a.sq h.right a.right,?_,?_⟩
  · exact defect_product (entries_L2 h.left) h.sq (entries_L2 a.left) a.sq
      ((paired_self h.left).mono h.nonneg).bound h.self h.bound a.bound
  exact defect_product h.sq h.sq a.sq a.sq h.self h.self h.self a.self


end Monitoring.Refine
