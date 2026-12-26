import RefineSmall

/-! # Centered estimates on independent blocks -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ}

theorem change_record {u : Ω → ℂ} {f : Λ → Ω} (hf : MeasurePreserving f ρ μ)
    (hu : Measurable u) : (∫ ω, u ω ∂μ) = ∫ p, u (f p) ∂ρ := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hu.aestronglyMeasurable]

theorem one_complete (ξ : Measure Ω) [IsProbabilityMeasure ξ] :
    Sector.complete ξ (fun _ => (1 : Mat k)) :=
  ⟨constant_entries _,fun i j => by simp [integrable_const]⟩

theorem mean_norm [IsProbabilityMeasure ξ] (h : Sector.complete ξ K) (i j : Occ k) :
    ‖∫ ω, K ω i j ∂ξ‖ ≤ 1 := by
  simpa only [one_apply_eq,star_one,one_mul] using
    cross_weight_le_one (one_complete ξ) h i i i j

theorem Near.of_mean [IsProbabilityMeasure ξ] (h : Sector.complete ξ K)
    (a : ∀ i j, ‖(∫ ω, K ω i j ∂ξ) - (1 : Mat k) i j‖ ≤ e) :
    Near ξ K e := by
  refine ⟨one_complete ξ,h,fun i j => ?_⟩
  simpa only [cross_apply,conjTranspose_one,one_mul] using a i j

variable [IsProbabilityMeasure ξ] [IsProbabilityMeasure η] {f : Ω × Ω → Ω}

theorem Small.mul_entry {u : Ω → ℂ} (h : Small ξ u e)
    (a : Sector.complete η Y) (hf : MeasurePreserving f (ξ.prod η) μ)
    (hu : ∀ p, u (f p) = u p.1) (hy : ∀ p, Y (f p) = Y p.2) (i j : Occ k) :
    Small μ (fun ω => u ω * Y ω i j) e := by
  let v := fun ω => u ω * Y ω i j
  have hm : Measurable v := h.meas.mul (a.1 i j)
  have hv : Measurable (fun ω => ‖v ω‖ ^ 2) := hm.norm.pow_const 2
  have hj := entries_L2 a i j
  have hd (p : Ω × Ω) : ‖v (f p)‖ ^ 2 = ‖u p.1‖ ^ 2 * ‖Y p.2 i j‖ ^ 2 := by
    simp only [v,hu,hy,norm_mul,mul_pow]
  have hs : MemLp v 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply (hf.integrable_comp hv.aestronglyMeasurable).mp
    simp only [Function.comp_def,hd]
    exact ((memLp_two_iff_integrable_sq_norm h.sq.aestronglyMeasurable).mp h.sq).mul_prod
      ((memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj)
  refine ⟨hm,hs,?_,?_⟩
  · change ‖hs.toLp v‖ ^ 2 ≤ 2 * e
    rw [lp_norm_sq,← hf.map_eq,integral_map hf.measurable.aemeasurable hv.aestronglyMeasurable]
    simp_rw [hd]
    rw [integral_prod_mul (fun ω => ‖u ω‖ ^ 2) (fun ω => ‖Y ω i j‖ ^ 2),
      ← lp_norm_sq h.sq, ← lp_norm_sq hj]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (entry_norm a i j))).trans h.norm
  · change ‖∫ ω, v ω ∂μ‖ ≤ e
    rw [change_record hf hm]
    simp only [v,hu,hy]
    rw [integral_prod_mul u (fun ω => Y ω i j),norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mean_norm a i j)).trans h.mean

end Monitoring.Refine
