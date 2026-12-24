import Monitoring.EnergySelect
import Monitoring.LimitLeg

/-! Mean-square convergence of the record matrices controls each
Hilbert space inner product appearing in the completeness condition. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}

open scoped InnerProductSpace

variable {f g : Ω → ℂ} {s : ℕ → Ω → ℂ}

theorem toL2_inner (hf : MemLp f 2 ξ) (hg : MemLp g 2 ξ) :
    Integrable (fun ω => star (f ω) * g ω) ξ ∧
      (∫ ω, star (f ω) * g ω ∂ξ) = ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  have he : (fun ω => ⟪hf.toLp f ω, hg.toLp g ω⟫_ℂ) =ᵐ[ξ] fun ω => star (f ω) * g ω := by
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ω h k
    rw [h,k,RCLike.inner_apply,mul_comm]
    rfl
  exact ⟨(L2.integrable_inner (𝕜:=ℂ) _ _).congr he,
    (integral_congr_ae he.symm).trans (L2.inner_def _ _).symm⟩

theorem toL2_limit (hs : ∀ i, MemLp (s i) 2 ξ) (hf : MemLp f 2 ξ)
    (he : Tendsto (fun i => eLpNorm (s i - f) 2 ξ) atTop (𝓝 0)) :
    Tendsto (fun i => (hs i).toLp (s i)) atTop (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub,Lp.norm_toLp]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

theorem mem_at_limit (hs : ∀ i, MemLp (s i) 2 ξ) (hf : Measurable f)
    (he : Tendsto (fun i => eLpNorm (s i - f) 2 ξ) atTop (𝓝 0)) :
    MemLp f 2 ξ := by
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))).exists
  have h : MemLp (s i - f) 2 ξ :=
    ⟨(hs i).aestronglyMeasurable.sub hf.aestronglyMeasurable,hi⟩
  simpa only [sub_sub_cancel] using (hs i).sub h

end Monitoring.Approximation
