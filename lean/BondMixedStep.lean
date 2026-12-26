import BondDiagonalNoise

/-! A renormalized Euler factor for a mixed diagonal and hopping
Brownian coefficient. Over any mesh the omitted scalar exponent is
bounded by the product of the mesh size and the elapsed time. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory
variable {V Ω : Type*} [Fintype V] {D A : Operator V} {R b : ℝ} {z : ℂ}

theorem twice_mass (x y : V → ℂ) :
    squareMass (x+y) ≤ 2*(squareMass x + squareMass y) := by
  have h := mass_add_real x y 1
  have h' := mass_add_real x y (-1)
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul] at h h'
  linarith [mass_zero_le (x + -y)]

theorem mixed_vector (hr : 1 ≤ R) (hp : normCap (D+A) b) (hm : normCap (D-A) b)
    (hz : ‖z‖ ≤ R) (x : V → ℂ) :
    squareMass ((D+z • A) *ᵥ x) ≤ (2*R^2*b^2) * squareMass x := by
  rw [add_mulVec,smul_mulVec_assoc]
  refine (twice_mass _ _).trans ?_
  rw [mass_scalar,Complex.normSq_eq_norm_sq]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (mass_zero_le (A *ᵥ x))
  have hg := mul_le_mul_of_nonneg_right
    (show 1 ≤ R^2 by nlinarith) (mass_zero_le (D *ᵥ x))
  linarith [mul_le_mul_of_nonneg_left (joint_norm hp hm x) (sq_nonneg R)]

def noiseDrift (D A : Operator V) (z : ℂ) :=
  (-(1:ℂ)/2) • ((D+z • A)*(D+z • A))

def noisePart (D A : Operator V) (z : ℂ) :=
  (-Complex.I) • (D+z • A)

theorem drift_vector (hr : 1 ≤ R) (hp : normCap (D+A) b) (hm : normCap (D-A) b)
    (hz : ‖z‖ ≤ R) (x : V → ℂ) :
    squareMass (noiseDrift D A z *ᵥ x) ≤ R^4*b^4*squareMass x := by
  rw [noiseDrift,smul_mulVec_assoc,← mulVec_mulVec,mass_scalar]
  have he : Complex.normSq (-(1:ℂ)/2) = 1/4 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [he]
  have ht := mixed_vector hr hp hm hz
  linarith [ht ((D+z • A) *ᵥ x),mul_le_mul_of_nonneg_left (ht x)
    (by positivity : 0 ≤ 2*R^2*b^2)]

variable [MeasurableSpace Ω] {ξ : Measure Ω} {K : Ω → Operator V}

theorem rebalance {c e : ℝ} (h : vectorBound ξ K (Real.exp (c+e))) :
    vectorBound ξ (fun ω => (Real.exp (-e/2) : ℂ) • K ω) (Real.exp c) := by
  constructor
  · intro i j
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (h.1 i j)
  intro x
  simp only [smul_mulVec_assoc,mass_scalar]
  obtain ⟨hi,he⟩ := h.2 x
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (Complex.normSq_nonneg _)).trans_eq ?_
  rw [Complex.normSq_ofReal,← mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

variable [DecidableEq V] [IsProbabilityMeasure ξ] {dt : ℝ} {W : Ω → ℝ}

def dampedGate (D A : Operator V) (R b dt : ℝ) (W : Ω → ℝ) (z : ℂ) (ω : Ω) :=
  (Real.exp (-(dt^2*(R^4*b^4))/2) : ℂ) •
    updateOp (noiseDrift D A z) (noisePart D A z) dt (W ω)

theorem Innovation.mixed_step (hw : Innovation ξ W dt) (ht : 0 ≤ dt)
    (hr : 1 ≤ R) (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (hz : ‖z‖ ≤ R) :
    vectorBound ξ (dampedGate D A R b dt W z)
      (Real.exp (dt*(2*(R^2+1/4)*b^2))) := by
  apply rebalance (e:=dt^2*(R^4*b^4)) (K:=fun ω =>
    updateOp (noiseDrift D A z) (noisePart D A z) dt (W ω))
  apply hw.euler_bound ht _ (drift_vector hr hp hm hz)
  intro x
  rw [noiseDrift,noisePart,smul_mulVec_assoc,smul_mulVec_assoc,← mulVec_mulVec]
  exact mixed_cap hd ha hp hm hz x

end Monitoring.Bond