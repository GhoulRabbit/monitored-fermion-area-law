import LimitMain

/-! Construct the continuum instrument directly from finite products.
The local consistency estimates compare two finite resolutions.
No target matrix or limiting normal frame is supplied. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector MeasureTheory Filter Topology
open scoped ENNReal

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {Z : ℕ → Ω → Mat k} {K : Ω → Mat k}

theorem rows_of_square (he : entrywise K) (h : square ξ K) :
    MemLp (fun ω => rowsOf (K ω)) 2 ξ := by
  have hs : MemLp (fun ω => ∑ i, ∑ j, ‖K ω i j‖) 2 ξ :=
    memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ => (h i j).norm))
  refine hs.mono' (row_measurable he).aestronglyMeasurable (Eventually.of_forall ?_)
  intro ω
  have hp i : 0 ≤ ∑ j, ‖K ω i j‖ := sum_nonneg fun _ _ => norm_nonneg _
  have ht := sum_nonneg (s:=univ) (fun i _ => hp i)
  apply (pi_norm_le_iff_of_nonneg ht).2
  intro i
  apply (pi_norm_le_iff_of_nonneg ht).2
  intro j
  exact (single_le_sum (f:=fun a => ‖K ω i a‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (fun a _ => hp a) (mem_univ i))

theorem rows_L2 (h : Sector.complete ξ K) :
    MemLp (fun ω => rowsOf (K ω)) 2 ξ := rows_of_square h.1 (entries_L2 h)

structure Refinement (ξ : Measure Ω) (Z : ℕ → Ω → Mat k) where
  c : ℝ
  t : ℝ
  mesh : ℕ → ℝ
  remainder : ℕ → ℝ
  pos : 0 ≤ c
  nn : ∀ n, 0 ≤ mesh n
  small : Tendsto mesh atTop (𝓝 0)
  consistent : Tendsto remainder atTop (𝓝 0)
  compare : ∀ n m, n ≤ m → ∃ x : MatrixError k ξ,
    (∀ᵐ ω ∂ξ, ∀ i j, Z m ω i j - Z n ω i j = x ω (i,j)) ∧
    TimeGrid.localGrid x c t (mesh n) (remainder n)

namespace Refinement
variable (h : Refinement ξ Z)

def error (n : ℕ) :=
  Real.exp ((1+2*(4*h.c))*h.t) * (2*((4*h.c)*(h.mesh n*h.t) + 4*h.remainder n))

theorem error_limit : Tendsto h.error atTop (𝓝 0) := by
  simpa [error] using ((((h.small.mul_const h.t).const_mul (4*h.c)).add
    (h.consistent.const_mul 4)).const_mul 2).const_mul (Real.exp ((1+2*(4*h.c))*h.t))

include h in
theorem cauchy (hz : ∀ n, MemLp (fun ω => rowsOf (Z n ω)) 2 ξ) :
    CauchySeq (fun n => (hz n).toLp _) := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨n,hn⟩ := (h.error_limit.eventually (gt_mem_nhds (sq_pos_of_pos he))).exists
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨x,heq,hg⟩ := h.compare n m hm
  have hb : ‖x‖^2 ≤ h.error n :=
    hg.reaches_grid.bound (mul_nonneg (by norm_num) h.pos) (h.nn n)
  have hx : ‖x‖ < ε := by nlinarith [hb.trans_lt hn]
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp]
  refine lt_of_le_of_lt ?_ hx
  have hd := error_norm (D:=(fun ω => rowsOf (Z m ω)) - fun ω => rowsOf (Z n ω)) x heq
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

include h in
theorem limit_rows (hz : ∀ n, MemLp (fun ω => rowsOf (Z n ω)) 2 ξ) :
    ∃ K : Ω → Mat k, entrywise K ∧ strong ξ Z K := by
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete (h.cauchy hz)
  let K := fun ω => Matrix.of (Y ω)
  have hk : entrywise K := by
    intro i j
    have hc : Continuous (fun M : RecordRows k => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hc.measurable.comp (Lp.stronglyMeasurable Y).measurable
  have ht : strong ξ Z K := by
    have hh := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hY)
    rw [ENNReal.ofReal_zero] at hh
    have he (n : ℕ) : eLpNorm ((fun ω => rowsOf (Z n ω)) - fun ω => rowsOf (K ω)) 2 ξ =
        ENNReal.ofReal ‖(hz n).toLp _ - Y‖ := by
      change eLpNorm ((fun ω => rowsOf (Z n ω)) - (Y : Ω → RecordRows k)) 2 ξ = _
      rw [← Lp.enorm_toLp ((hz n).sub (Lp.memLp Y)),MemLp.toLp_sub,
        Lp.toLp_coeFn Y (Lp.memLp Y),ofReal_norm_eq_enorm]
    unfold strong
    simp_rw [he]
    exact hh
  exact ⟨K,hk,ht⟩

include h in
theorem limit (hz : ∀ n, Sector.complete ξ (Z n)) :
    ∃ K : Ω → Mat k, Sector.complete ξ K ∧ strong ξ Z K := by
  obtain ⟨K,hk,ht⟩ := h.limit_rows (fun n => rows_L2 (hz n))
  exact ⟨K,ht.complete hz hk,ht⟩

end Refinement
end Monitoring.Approximation