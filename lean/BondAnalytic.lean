import BondMixed
import FreshRecords

/-! Analytic record families on a finite grid. Multiplication uses
fresh records, so it adds the logarithms of the second-moment costs. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Function Metric
variable {D I Ω Λ : Type*} [Fintype D] [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ}
    {l : List I} {R c d : ℝ}
    {K : (I → ℂ) → Ω → Operator D} {L : (I → ℂ) → Λ → Operator D}

structure AnalyticBlock (ξ : Measure Ω) (l : List I) (R : ℝ)
    (K : (I → ℂ) → Ω → Operator D) (c : ℝ) : Prop where
  entries : ∀ z, entrywise (K z)
  sections : ∀ i ∈ l, ∀ y : I → ℂ,
    entrywise (fun p : ℂ × Ω => K (update y i p.1) p.2)
  entire : ∀ i ∈ l, ∀ y : I → ℂ, ∀ ω a b,
    Differentiable ℂ (fun z => K (update y i z) ω a b)
  cost : ∀ y : I → ℂ, (∀ i ∈ l, ‖y i‖ ≤ R) →
    vectorBound ξ (K y) (Real.exp c)

theorem AnalyticBlock.regular (hk : AnalyticBlock ξ l R K c) :
    regular ξ R l K := by
  intro i hi y
  exact ⟨hk.sections i hi y, Filter.Eventually.of_forall fun ω a b =>
    (hk.entire i hi y ω a b).differentiableOn⟩

theorem AnalyticBlock.fixed {A : Ω → Operator D}
    (ha : vectorBound ξ A 1) : AnalyticBlock ξ l R (fun _ => A) 0 := by
  refine ⟨fun _ => ha.1, fun _ _ _ => ha.1.precompose measurable_snd,
    fun _ _ _ _ _ _ => differentiable_const _, fun _ _ => ?_⟩
  simpa only [Real.exp_zero] using ha

theorem AnalyticBlock.relax (hk : AnalyticBlock ξ l R K c) (h : c ≤ d) :
    AnalyticBlock ξ l R K d := by
  refine ⟨hk.entries,hk.sections,hk.entire,?_⟩
  intro y hy
  have hb := hk.cost y hy
  refine ⟨hb.1,fun x => ⟨(hb.2 x).1,(hb.2 x).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem AnalyticBlock.fresh [SFinite ξ] [SFinite η]
    (hk : AnalyticBlock ξ l R K c) (hl : AnalyticBlock η l R L d) :
    AnalyticBlock (ξ.prod η) l R (fun z p => L z p.2 * K z p.1) (d+c) := by
  refine ⟨fun z => ((hl.entries z).precompose measurable_snd).product
    ((hk.entries z).precompose measurable_fst),?_,?_,?_⟩
  · intro i hi y
    exact ((hl.sections i hi y).precompose
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).product
      ((hk.sections i hi y).precompose
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  · intro i hi y p a b
    simp only [Matrix.mul_apply]
    exact Differentiable.sum fun j _ =>
      (hl.entire i hi y p.2 a j).mul (hk.entire i hi y p.1 j b)
  · intro y hy
    rw [Real.exp_add]
    exact (hk.cost y hy).fresh (hl.cost y hy) (Real.exp_pos _).le

end Monitoring.Bond