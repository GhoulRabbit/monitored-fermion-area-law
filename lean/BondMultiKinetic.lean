import BondMultiPath
import BondMultiExpect
import BondMixedStep

/-! Second moments of exact noncommuting quadratic gates. For a
one-dimensional real normal innovation we work with the whole
matrix exponential, including the diagonal part of the same bond. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory
variable {V : Type*} [Fintype V] {D A : Operator V} {R b dt : ℝ} {z : ℂ}

theorem speed_estimate (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (hz : ‖z‖ ≤ R) (x : V → ℂ) :
    driftPair x (noisePart D A z *ᵥ x) ≤ 2*R*b*squareMass x := by
  have hA : normCap A b :=
    ⟨hp.1,fun y => (le_add_of_nonneg_left (mass_zero_le _)).trans (joint_norm hp hm y)⟩
  have h0 := deterministic hd 1 x
  simp only [mul_one,Complex.one_im,mul_zero,zero_mul] at h0
  rw [noisePart,smul_mulVec_assoc,add_mulVec,smul_mulVec_assoc,smul_add,smul_smul,
    drift_add,h0,zero_add]
  exact det_cap ha hA hz x

theorem acceleration_formula (D A : Operator V) (z : ℂ) (x : V → ℂ) :
    2*squareMass (noisePart D A z *ᵥ x) +
      driftPair x (noisePart D A z *ᵥ (noisePart D A z *ᵥ x)) =
      2*mixedDrift D A z x := by
  simp only [noisePart,mixedDrift,smul_mulVec_assoc,Matrix.mulVec_smul,smul_smul,
    driftPair,dotProduct_smul,smul_eq_mul,neg_mul,mul_neg,neg_neg,Complex.I_mul_I,
    Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im]
  ring

variable [DecidableEq V]

theorem drive_mass (ht : 0 ≤ dt) (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (hz : ‖z‖ ≤ R) (x : V → ℂ) :
    squareMass (orbit (noisePart D A z) x dt) ≤
      Real.exp (dt*(2*R*b)) * squareMass x := by
  have h := ode_first (mass_deriv (noisePart D A z) x)
    (c:=2*R*b) (fun _ => speed_estimate hd ha hp hm hz _) dt ht
  simpa only [orbit,zero_smul,NormedSpace.exp_zero,one_mulVec,mul_comm dt] using h

theorem shake_mass (ht : 0 ≤ dt) (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (hz : ‖z‖ ≤ R) (x : V → ℂ) :
    Integrable (fun y => squareMass (orbit (noisePart D A z) x (whiteStep dt y))) white ∧
    (∫ y, squareMass (orbit (noisePart D A z) x (whiteStep dt y)) ∂white) ≤
      Real.exp (dt*(2*(R^2+1/4)*b^2)) * squareMass x := by
  let c := Real.sqrt (4*(R^2+1/4)*b^2)
  have ec : c^2 = 4*(R^2+1/4)*b^2 := Real.sq_sqrt (by positivity)
  have h1 (v : V → ℂ) :
      2*squareMass (noisePart D A z *ᵥ v) +
      driftPair v (noisePart D A z *ᵥ (noisePart D A z *ᵥ v)) ≤ c^2*squareMass v := by
    rw [acceleration_formula,ec]
    linarith [mixed_cap hd ha hp hm hz v]
  have hh := gaussian_average ht (f:=fun t => squareMass (orbit (noisePart D A z) x t))
    (c:=c) (fun _ => mass_zero_le _) (mass_deriv _ _) (mass_deriv2 _ _) (fun _ => h1 _)
  rw [show dt*c^2/2 = dt*(2*(R^2+1/4)*b^2) by rw [ec]; ring] at hh
  simpa only [orbit,zero_smul,NormedSpace.exp_zero,one_mulVec] using hh

end Monitoring.Bond