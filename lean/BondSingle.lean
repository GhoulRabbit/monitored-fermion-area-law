import BondReflect

/-! The ordinary amplified instrument. The input is an arbitrary matrix
on the system and a finite spectator, not just a state. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Function
open scoped Kronecker
variable {D I Ω J : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]
    [MeasurableSpace Ω] {ξ : Measure Ω} {l : List I} {R c : ℝ}
    {K : (I → ℂ) → Ω → Operator D}
    [Fintype J] [DecidableEq J]

def amp (J : Type*) [DecidableEq J] (A : Operator D) :=
    A ⊗ₖ (1 : Operator J)

def extension (K : (I → ℂ) → Ω → Operator D)
    (X : Operator (D × J)) (y : I → ℂ) (ω : Ω) :=
  amp J (K y ω) * X * (amp J (K (mirror y) ω))ᴴ

omit [Fintype D] [DecidableEq D] [Fintype J] in
theorem amp_entries {M : Ω → Operator D} (hm : entrywise M) :
    entrywise (fun ω => amp J (M ω)) := by
  intro i j
  simp only [amp,kronecker_apply]
  exact (hm _ _).mul measurable_const

omit [DecidableEq D] in
theorem AnalyticBlock.instrument (p : AnalyticBlock ξ l R K c) (X : Operator (D × J)) :
    Monitoring.Bond.regular ξ R l (extension K X) := by
  intro i hi y
  constructor
  · have hm := p.sections i hi y
    have hn : entrywise (fun q : ℂ × Ω => K (mirror (update y i q.1)) q.2) := by
      simp_rw [mirror_update]
      exact (p.sections i hi (mirror y)).precompose
        ((Complex.continuous_conj.measurable.comp measurable_fst).prodMk measurable_snd)
    exact ((amp_entries hm).product (constant_entries X)).product (amp_entries hn).adjoint
  refine Eventually.of_forall fun ω a b => Differentiable.differentiableOn ?_
  simp only [extension, Matrix.mul_apply,amp,kronecker_apply,conjTranspose_apply,StarMul.star_mul]
  apply Differentiable.sum
  intro j _
  apply Differentiable.mul
  · apply Differentiable.sum
    intro k _
    exact ((p.entire i hi y ω _ _).mul_const _).mul_const _
  change Differentiable ℂ (fun z => star (K (mirror (update y i z)) ω b.1 j.1 *
    (1 : Operator J) b.2 j.2))
  simp only [StarMul.star_mul]
  exact (p.adjoint_entire i hi y ω j.1 b.1).const_mul _

theorem AnalyticBlock.physical (p : AnalyticBlock ξ l R K c)
    (y : I → ℂ) (hy : ∀ i ∈ l, ‖y i‖ = R) (X : Operator (D × J)) :
    recordPrice ξ (extension K X y) (Real.exp c * schmidtSum X) := by
  have hz : ∀ i ∈ l, ‖mirror y i‖ ≤ R := by
    intro i hi
    rw [mirror,Complex.norm_conj,hy i hi]
  have hq := record_pair_price (p.cost y (fun i hi => (hy i hi).le))
    (p.cost (mirror y) hz) (Real.exp_pos _).le (Real.exp_pos _).le X
  rwa [← pow_two, Real.sqrt_sq (Real.exp_pos _).le] at hq

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {ξ₀ : Measure Ω₀} [SFinite ξ₀]
    {F : (I → ℂ) → Ω₀ → Operator D} {h ν τ : ℝ}

theorem budget.single (p : budget ξ₀ l F h ν τ) (hr : 1 < R) (hl : l.Nodup)
    (X : Operator (D × J)) :
    recordPrice ξ₀ (mixed l (extension F X) 0)
      (Monitoring.price R h ν τ ^ l.length * schmidtSum X) := by
  have hi := p.total (by linarith : 0 ≤ R)
  rw [Monitoring.price,div_pow,div_mul_eq_mul_div,← Real.exp_nat_mul]
  apply mixed_price l 0 hr hl (hi.instrument X)
  exact fun y hy _ => hi.physical y hy X

end Monitoring.Bond