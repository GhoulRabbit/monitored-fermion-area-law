import BondMultiPath
import BondMixedStep

/-! The unmodified matrix exponential of a diagonal and a hopping
term sharing one noise coordinate. The physical switches are exactly
unitary, including the switch that leaves only the diagonal term. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory NormedSpace Function Frame Clip Sector
open scoped ComplexConjugate
variable {V I Ω : Type*} [Fintype V] [DecidableEq V] {e : I}
    {D A : Operator V} {z : ℂ} {r : ℝ}

def spin (D A : Operator V) (z : ℂ) (r : ℝ) :=
  exp ℂ ((-Complex.I * (r:ℂ)) • (D + z • A))

def spindle (D A : Operator V) (e : I) (w : Ω → ℝ) (y : I → ℂ) (ω : Ω) :=
  spin D A (y e) (w ω)

attribute [local instance] Matrix.linftyOpSemiNormedRing Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

theorem spin_orbit (D A : Operator V) (z : ℂ) (r : ℝ) (x : V → ℂ) :
    spin D A z r *ᵥ x = orbit (noisePart D A z) x r := by
  rw [orbit,noisePart,spin,exp_eq_exp ℝ ℂ (Operator V)]
  have he : r • ((-Complex.I) • (D + z • A)) =
      (-Complex.I * (r:ℂ)) • (D + z • A) := by
    rw [MulAction.mul_smul,Complex.coe_smul,smul_comm]
  rw [he]

theorem spin_unitary (hd : Dᴴ = D) (ha : Aᴴ = A) (hz : star z = z) (r : ℝ) :
    (spin D A z r)ᴴ * spin D A z r = 1 := by
  let G := (-Complex.I * (r:ℂ)) • (D + z • A)
  have h : Gᴴ = -G := by
    unfold G
    rw [conjTranspose_smul,conjTranspose_add,conjTranspose_smul,hd,ha,hz,
      Complex.star_def,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,
      neg_mul,neg_smul,neg_neg]
  change (exp ℂ G)ᴴ * exp ℂ G = 1
  rw [← Matrix.exp_conjTranspose,h,← Matrix.exp_add_of_commute ℂ _ _
    ((Commute.refl G).neg_left),neg_add_cancel,exp_zero]

theorem spin_continuous (D A : Operator V) (i j : V) :
    Continuous (fun p : ℂ × ℝ => spin D A p.1 p.2 i j) := by
  let H := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact H.continuous.comp (exp_continuous.comp (show Continuous (fun p : ℂ × ℝ =>
    (-Complex.I * (p.2:ℂ)) • (D + p.1 • A)) by fun_prop))

theorem spin_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (D A : Operator V) (r : ℝ) (i j : V) :
    Differentiable ℂ (fun z => spin D A (f z) r i j) := by
  let H := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have he : Differentiable ℂ (exp ℂ : Operator V → Operator V) :=
    fun x => (exp_analytic x).differentiableAt
  exact H.differentiable.comp (he.comp
    (((differentiable_const D).add (hf.smul (differentiable_const A))).const_smul _))

variable [MeasurableSpace Ω] {ξ : Measure Ω} {w : Ω → ℝ} {k : ℕ}

theorem spindle_entries (D A : Operator V) (e : I) (hw : Measurable w) (y : I → ℂ) :
    entrywise (spindle D A e w y) := by
  intro i j
  have h : Measurable (fun ω => (y e,w ω)) := measurable_const.prodMk hw
  have hm := (spin_continuous D A i j).measurable.comp h
  simpa only [Function.comp_def,spindle] using hm

theorem spindle_complete [IsProbabilityMeasure ξ] [DecidableEq I] {D A : Mat k}
    (hd : Dᴴ = D) (ha : Aᴴ = A) (e : I) (hw : Measurable w) (T : Finset I) :
    Sector.complete ξ (spindle D A e w (activate T)) := by
  have hz : star (activate T e) = activate T e := by simp [activate]
  refine ⟨spindle_entries D A e hw _,?_⟩
  intro i j
  simp only [spindle,spin_unitary hd ha hz]
  simp [integrable_const]

end Monitoring.Bond