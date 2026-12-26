import RefineSim

/-! # First-order bounds for a centered Euler increment. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {a b t : ℝ} [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]

structure FirstOrder (ξ : Measure Ω) (K L : Ω → Mat k) (t a : ℝ) : Prop where
  pos : 0 ≤ a
  pair : AlmostPaired ξ K L (a*t^2)
  near : Near ξ K (a*t)
  inc : ∀ i j, Small ξ (fun ω => L ω i j - (1:Mat k) i j) (a*t)

omit [IsProbabilityMeasure ξ] in
theorem Small.mono {u : Ω → ℂ} (h : Small ξ u e) (he : e ≤ d) : Small ξ u d :=
  ⟨h.meas,h.sq,h.norm.trans (by linarith only [he]),h.mean.trans he⟩

theorem Small.plus {u v : Ω → ℂ} (h : Small ξ u e) (a : Small ξ v d) :
    Small ξ (fun ω => u ω + v ω) (2*(e+d)) := by
  refine ⟨h.meas.add a.meas,h.sq.add a.sq,?_,?_⟩
  · change ‖(h.sq.add a.sq).toLp _‖ ^ 2 ≤ _
    rw [MemLp.toLp_add]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith only [h.norm,a.norm,sq_nonneg (‖h.sq.toLp _‖ - ‖a.sq.toLp _‖)]
  · rw [integral_add (h.sq.integrable (by norm_num)) (a.sq.integrable (by norm_num))]
    exact (norm_add_le _ _).trans ((add_le_add h.mean a.mean).trans
      (by linarith only [h.nonneg,a.nonneg]))

theorem small_of_moment (h : AlmostPaired ξ K L e)
    (hl : ∀ i j, ‖(∫ ω, L ω i j ∂ξ) - (1:Mat k) i j‖ ≤ d) (i j : Occ k) :
    Small ξ (fun ω => L ω i j - (1:Mat k) i j) (e + d) := by
  have hp := (Complex.abs_re_le_norm _).trans (hl j j)
  have hq := (Complex.abs_re_le_norm _).trans (h.self j j)
  have hu := one_complete (k:=k) ξ
  have ha : (∫ ω, L ω j j ∂ξ) = cross ξ (fun _ => 1) L j j := by
    simp [cross_apply]
  rw [ha,Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries (entries_L2 hu) h.sq j j).2, Complex.re_sum] at hp
  rw [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries h.sq h.sq j j).2, Complex.re_sum] at hq
  have hre (v : Lp ℂ 2 ξ) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  simp only [hre] at hq
  have hi := entries_L2 hu i j
  have hh := h.sq i j
  refine ⟨(h.right i j).sub measurable_const,hh.sub hi,?_,?_⟩
  · change ‖(hh.sub hi).toLp _‖ ^ 2 ≤ _
    rw [MemLp.toLp_sub,norm_sub_rev]
    apply (single_le_sum (f:=fun r =>
      ‖(entries_L2 hu r j).toLp _ - (h.sq r j).toLp _‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    simp only [norm_sub_sq (𝕜:=ℂ), RCLike.re_to_complex, sum_add_distrib, sum_sub_distrib,
      ← Finset.mul_sum]
    rw [column_norm hu]
    linarith only [(abs_le.mp hp).1,(abs_le.mp hq).2,h.nonneg]
  · rw [integral_sub (hh.integrable (by norm_num)) (integrable_const _)]
    simpa using (hl i j).trans (le_add_of_nonneg_left h.nonneg)


end Monitoring.Refine
