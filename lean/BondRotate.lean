import BondCap
import FreshRecords
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A scalar functional calculus for exponential gates, with no
normalization assumptions on the input. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem move_unitary {U : Matrix D D ℂ} (hu : Uᴴ * U = 1) (x : D → ℂ) :
    squareMass (U *ᵥ x) = squareMass x := by
  apply Complex.ofReal_injective
  rw [← star_self_mass,← star_self_mass,star_mulVec,← dotProduct_mulVec,
    mulVec_mulVec,hu,one_mulVec]

def rotate (U : Matrix D D ℂ) (d : D → ℂ) :=
  U * diagonal d * Uᴴ

theorem exp_rotate {U : Matrix D D ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (d : D → ℂ) :
    NormedSpace.exp ℂ (rotate U d) = rotate U (fun i => Complex.exp (d i)) := by
  let V : (Matrix D D ℂ)ˣ := ⟨U,Uᴴ,hv,hu⟩
  have he : NormedSpace.exp ℂ d = fun i => Complex.exp (d i) := by
    funext i
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp ℂ (Pi.evalRingHom (fun _ : D => ℂ) i) (continuous_apply i) d
  unfold rotate
  have hx : NormedSpace.exp ℂ (U * diagonal d * Uᴴ) =
      U * NormedSpace.exp ℂ (diagonal d) * Uᴴ := Matrix.exp_units_conj ℂ V _
  rw [hx, Matrix.exp_diagonal,he]

theorem rotate_scale (U : Matrix D D ℂ) (d : D → ℂ) (z : ℂ) :
    z • rotate U d = rotate U (fun i => z * d i) := by
  rw [rotate,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  rfl

theorem rotate_exp {U : Matrix D D ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (b : D → ℝ) (z : ℂ) :
    NormedSpace.exp ℂ (z • rotate U (fun i => (b i:ℂ))) =
      rotate U (fun i => Complex.exp (z * b i)) := by
  rw [rotate_scale,exp_rotate hu hv]

theorem rotate_action {U : Matrix D D ℂ} (hu : Uᴴ * U = 1)
    (d : D → ℂ) (x : D → ℂ) :
    squareMass (rotate U d *ᵥ x) =
      ∑ i, Complex.normSq (d i) * Complex.normSq ((Uᴴ *ᵥ x) i) := by
  rw [rotate,← mulVec_mulVec,← mulVec_mulVec,move_unitary hu]
  simp only [squareMass, mulVec_diagonal,Complex.normSq_mul]

theorem normCap.spectrum {U : Matrix D D ℂ} {h : ℝ} {b : D → ℝ}
    (hu : Uᴴ * U = 1) (hc : normCap (rotate U (fun i => (b i:ℂ))) h) (j : D) :
    |b j| ≤ h := by
  let x : D → ℂ := Pi.single j 1
  have hx := hc.2 (U *ᵥ x)
  rw [rotate_action hu,move_unitary hu,mulVec_mulVec,hu,one_mulVec] at hx
  apply le_of_sq_le_sq _ hc.1
  simpa only [squareMass,x,Pi.single_apply,Complex.normSq_eq_norm_sq,Complex.norm_real,
    Real.norm_eq_abs,apply_ite norm,norm_zero,norm_one,ite_pow,zero_pow (by norm_num : 2 ≠ 0),
    one_pow,mul_ite,mul_zero,mul_one, sum_ite_eq',mem_univ, if_true] using hx

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

theorem rotate_bound {U : Matrix D D ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    {d : Ω → D → ℂ} {M : ℝ} (hm : ∀ i, Measurable (fun ω => d ω i))
    (hp : ∀ i, Integrable (fun ω => Complex.normSq (d ω i)) ξ ∧
      (∫ ω, Complex.normSq (d ω i) ∂ξ) ≤ M) :
    vectorBound ξ (fun ω => rotate U (d ω)) M := by
  have hD : entrywise (fun ω => diagonal (d ω)) := by
    intro i j
    by_cases h : i = j
    · subst j
      simpa only [diagonal_apply_eq] using hm i
    · simp only [diagonal_apply_ne _ h]
      exact measurable_const
  refine ⟨((constant_entries U).product hD).product (constant_entries Uᴴ),?_⟩
  intro x
  have hi (i : D) (_ : i ∈ univ) := (hp i).1.mul_const (Complex.normSq ((Uᴴ *ᵥ x) i))
  simp_rw [rotate_action hu]
  refine ⟨integrable_finset_sum univ hi,?_⟩
  rw [integral_finset_sum univ hi]
  have hv' : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,hv]
  rw [← move_unitary hv' x,squareMass,mul_sum]
  apply sum_le_sum
  intro i _
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hp i).2 (Complex.normSq_nonneg _)

end Monitoring.Bond