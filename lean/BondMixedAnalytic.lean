import BondMixedStep
import BondAnalytic

/-! Entire dependence and moment control of the mixed Euler factor.
The record coordinate may have any centered law of the stated variance. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Function
variable {V Ω I : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {ξ : Measure Ω} {D A : Operator V} {R b dt : ℝ} {W : Ω → ℝ}

theorem damped_entries (hw : Measurable W) (D A : Operator V) (R b dt : ℝ)
    {Z : Ω → ℂ} (hz : Measurable Z) : entrywise (fun ω => dampedGate D A R b dt W (Z ω) ω) := by
  intro i j
  simp only [dampedGate,updateOp,noiseDrift,noisePart,Matrix.smul_apply,
    Matrix.add_apply,Matrix.mul_apply,smul_eq_mul]
  refine measurable_const.mul ((measurable_const.add (measurable_const.mul
    (measurable_const.mul ?_))).add ?_)
  · exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add (hz.mul measurable_const)).mul
        (measurable_const.add (hz.mul measurable_const))
  · exact (Complex.continuous_ofReal.measurable.comp hw).mul
      (measurable_const.mul (measurable_const.add (hz.mul measurable_const)))

omit [MeasurableSpace Ω] in
theorem damped_entire (D A : Operator V) (R b dt : ℝ) (W : Ω → ℝ)
    {Z : ℂ → ℂ} (hz : Differentiable ℂ Z) (ω : Ω) (i j : V) :
    Differentiable ℂ (fun z => dampedGate D A R b dt W (Z z) ω i j) := by
  simp only [dampedGate,updateOp,noiseDrift,noisePart,Matrix.smul_apply,
    Matrix.add_apply,Matrix.mul_apply,smul_eq_mul]
  refine Differentiable.const_mul (((differentiable_const _).add ?_).add ?_) _
  · exact Differentiable.const_mul (Differentiable.const_mul
      (Differentiable.sum fun k _ =>
        ((differentiable_const _).add (hz.mul_const _)).mul
        ((differentiable_const _).add (hz.mul_const _))) _) _
  · exact (((differentiable_const _).add (hz.mul_const _)).const_mul _).const_mul _

variable [DecidableEq I] [IsProbabilityMeasure ξ] {e : I} {l : List I}

theorem Innovation.mixed_block (hw : Innovation ξ W dt) (ht : 0 ≤ dt)
    (hr : 1 ≤ R) (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (he : e ∈ l) :
    AnalyticBlock ξ l R (fun y => dampedGate D A R b dt W (y e))
      (dt*(2*(R^2+1/4)*b^2)) := by
  refine ⟨fun y => damped_entries hw.measurable D A R b dt measurable_const,?_,?_,
    fun y hy => hw.mixed_step ht hr hd ha hp hm (hy e he)⟩
  · intro i _ y
    apply damped_entries (hw.measurable.comp (measurable_snd : Measurable (Prod.snd : ℂ × Ω → Ω))) D A R b dt
      (Z:=fun p => update y i p.1 e)
    by_cases h : e = i
    · subst e
      simpa using (measurable_fst : Measurable (Prod.fst : ℂ × Ω → ℂ))
    simp only [update_of_ne h]
    exact measurable_const
  intro i _ y ω a c
  apply damped_entire D A R b dt W (Z:=fun z => update y i z e)
  by_cases h : e = i
  · subst e
    simp
  simp only [update_of_ne h]
  exact differentiable_const _

end Monitoring.Bond