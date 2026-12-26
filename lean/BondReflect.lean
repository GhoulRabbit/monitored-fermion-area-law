import BondSplit
import BondMobius
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Reflection is applied twice on the second leg. Conjugating the
values alone would destroy complex differentiability. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Function
open scoped ComplexConjugate Kronecker

theorem reflect_entire {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Differentiable ℂ (fun z => conj (f (conj z))) := by
  intro z
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((Complex.continuous_conj.tendsto (0:ℂ)).mono_left
        (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, map_eq_zero_iff _
      (starRingEnd ℂ).injective] using hx
  have hp := (h (conj z)).hasDerivAt.tendsto_slope_zero.comp hc
  have hh : HasDerivAt (fun w => conj (f (conj w))) (conj (deriv f (conj z))) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [Function.comp_def,smul_eq_mul,map_mul,map_sub,map_inv₀,map_add,
      starRingEnd_self_apply] using (Complex.continuous_conj.tendsto _).comp hp
  exact hh.differentiableAt

variable {D I Ω J : Type*} [Fintype D] [DecidableEq I]
    [MeasurableSpace Ω] {ξ : Measure Ω} {l : List I} {R c : ℝ}
    {K : (I → ℂ) → Ω → Operator D}

def mirror (z : I → ℂ) := fun i => conj (z i)

theorem mirror_update (z : I → ℂ) (i : I) (w : ℂ) :
    mirror (update z i w) = update (mirror z) i (conj w) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mirror]
  simp only [mirror,update_of_ne h]

theorem mirror_activate (s : Finset I) : mirror (activate s) = activate s := by
  funext i
  by_cases h : i ∈ s <;> simp [activate,mirror,h]

theorem AnalyticBlock.adjoint_entire (p : AnalyticBlock ξ l R K c)
    (i : I) (hi : i ∈ l) (y : I → ℂ) (ω : Ω) (a b : D) :
    Differentiable ℂ (fun z => (K (mirror (update y i z)) ω)ᴴ a b) := by
  simp only [mirror_update,conjTranspose_apply,Complex.star_def]
  exact reflect_entire (p.entire i hi (mirror y) ω b a)

theorem AnalyticBlock.adjoint_sections (p : AnalyticBlock ξ l R K c)
    (i : I) (hi : i ∈ l) (y : I → ℂ) :
    entrywise (fun q : ℂ × Ω => (K (mirror (update y i q.1)) q.2)ᴴ) := by
  simp_rw [mirror_update]
  exact ((p.sections i hi (mirror y)).precompose
    ((Complex.continuous_conj.measurable.comp measurable_fst).prodMk measurable_snd)).adjoint

end Monitoring.Bond