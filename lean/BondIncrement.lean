import BondCap
import FreshRecords

/-! Exact Euler increments of a single Itô channel.
A centered increment of variance dt is sufficient. No symmetry or
independence inside a single record is used. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
variable {D : Type*} [Fintype D]

theorem mass_add_real (x y : D → ℂ) (t : ℝ) :
    squareMass (x + (t:ℂ) • y) =
      squareMass x + t * driftPair x y + t^2 * squareMass y := by
  have he := congrArg Complex.re (star_self_mass (x + (t:ℂ) • y))
  rw [Complex.ofReal_re] at he
  rw [← he,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,
    add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,star_self_mass,star_self_mass,
    star_dotProduct y x,Complex.star_def]
  simp only [smul_eq_mul,Complex.add_re,Complex.ofReal_re,
    Complex.re_ofReal_mul,Complex.conj_re,driftPair]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

structure Innovation (ξ : Measure Ω) (W : Ω → ℝ) (dt : ℝ) : Prop where
  measurable : Measurable W
  finite : Integrable W ξ
  variance : Integrable (fun ω => W ω ^ 2) ξ
  zero : (∫ ω, W ω ∂ξ) = 0
  second : (∫ ω, W ω ^ 2 ∂ξ) = dt

variable [IsProbabilityMeasure ξ] {W : Ω → ℝ} {dt : ℝ}

theorem Innovation.mean_mass (hw : Innovation ξ W dt) (x y : D → ℂ) :
    Integrable (fun ω => squareMass (x + (W ω:ℂ) • y)) ξ ∧
    (∫ ω, squareMass (x + (W ω:ℂ) • y) ∂ξ) = squareMass x + dt * squareMass y := by
  have ha : Integrable (fun _ : Ω => squareMass x) ξ := integrable_const _
  have hb := hw.finite.mul_const (driftPair x y)
  have hc := hw.variance.mul_const (squareMass y)
  simp_rw [mass_add_real]
  refine ⟨(ha.add hb).add hc,?_⟩
  have hh : Integrable (fun ω => squareMass x + W ω * driftPair x y) ξ := ha.add hb
  rw [integral_add hh hc,integral_add ha hb,integral_mul_const,integral_mul_const,
    hw.zero,hw.second]
  simp

variable [DecidableEq D]

def updateOp (A B : Matrix D D ℂ) (dt : ℝ) (w : ℝ) :=
    1 + (dt:ℂ) • A + (w:ℂ) • B

theorem Innovation.euler_mass (hw : Innovation ξ W dt) (A B : Matrix D D ℂ) (x : D → ℂ) :
    Integrable (fun ω => squareMass (updateOp A B dt (W ω) *ᵥ x)) ξ ∧
    (∫ ω, squareMass (updateOp A B dt (W ω) *ᵥ x) ∂ξ) =
      squareMass x + dt * (driftPair x (A *ᵥ x) + squareMass (B *ᵥ x)) +
      dt^2 * squareMass (A *ᵥ x) := by
  simp only [updateOp,add_mulVec,one_mulVec,smul_mulVec_assoc]
  obtain ⟨hi,he⟩ := hw.mean_mass (x + (dt:ℂ) • (A *ᵥ x)) (B *ᵥ x)
  refine ⟨hi,he.trans ?_⟩
  rw [mass_add_real]
  ring

theorem Innovation.euler_bound (hw : Innovation ξ W dt) (hdt : 0 ≤ dt)
    {A B : Matrix D D ℂ} {c a : ℝ}
    (hc : ∀ x, driftPair x (A *ᵥ x) + squareMass (B *ᵥ x) ≤ c * squareMass x)
    (ha : ∀ x, squareMass (A *ᵥ x) ≤ a * squareMass x) :
    vectorBound ξ (fun ω => updateOp A B dt (W ω)) (Real.exp (dt*c + dt^2*a)) := by
  constructor
  · intro i j
    simp only [updateOp,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.add ((Complex.continuous_ofReal.measurable.comp hw.measurable).mul measurable_const)
  intro x
  obtain ⟨hi,he⟩ := hw.euler_mass A B x
  refine ⟨hi,he.trans_le ?_⟩
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc x) hdt))
    (mul_le_mul_of_nonneg_left (ha x) (sq_nonneg dt))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (mass_zero_le x))
  exact le_of_eq (by ring)

end Monitoring.Bond