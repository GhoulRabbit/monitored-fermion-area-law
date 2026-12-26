import BondGaussian
import BondRotate

/-! A diagonal random exponential gate and its exact second moment.
The same formula accommodates deterministic hopping, white noise
hopping, and a diffusive observation at an arbitrary phase. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory

def sample (dt : ℝ) (u v : ℂ) (x : ℝ) :=
    Complex.exp (u * (whiteStep dt x : ℂ) + v)

def logCost (dt : ℝ) (u v : ℂ) := 2 * dt * u.re^2 + 2 * v.re

theorem sample_moment {dt : ℝ} (ht : 0 ≤ dt) (u v : ℂ) :
    Integrable (fun x => Complex.normSq (sample dt u v x)) white ∧
    (∫ x, Complex.normSq (sample dt u v x) ∂white) =
      Real.exp (logCost dt u v) := by
  have h (x : ℝ) : Complex.normSq (sample dt u v x) =
      Real.exp (2*u.re * whiteStep dt x + 2*v.re) := by
    rw [sample, Complex.normSq_eq_norm_sq, Complex.norm_exp,
      Complex.add_re, Complex.re_mul_ofReal,pow_two,← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  obtain ⟨hi,he⟩ := gaussian_moment ht (2*u.re) (2*v.re)
  refine ⟨hi,he.trans ?_⟩
  rw [logCost]
  congr 1
  ring

variable {D : Type*} [Fintype D] [DecidableEq D]

def gate (U : Matrix D D ℂ) (dt : ℝ) (u v : D → ℂ) (x : ℝ) :=
    rotate U (fun i => sample dt (u i) (v i) x)

theorem gate_bound {U : Matrix D D ℂ} (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    {dt c : ℝ} (ht : 0 ≤ dt) {u v : D → ℂ} (hc : ∀ i, logCost dt (u i) (v i) ≤ c) :
    vectorBound white (gate U dt u v) (Real.exp c) := by
  apply rotate_bound hu hv
  · intro i
    exact (show Continuous (fun x => sample dt (u i) (v i) x) by
      unfold sample whiteStep
      fun_prop).measurable
  intro i
  obtain ⟨hi,he⟩ := sample_moment ht (u i) (v i)
  exact ⟨hi,he.trans_le (Real.exp_le_exp.mpr (hc i))⟩

theorem generator_re (z : ℂ) (b : ℝ) :
    (-Complex.I * z * (b:ℂ)).re = z.im * b := by
  rw [Complex.re_mul_ofReal]
  simp

theorem log_det {dt R h b : ℝ} {z : ℂ} (ht : 0 ≤ dt) (hz : ‖z‖ ≤ R) (hb : |b| ≤ h) :
    logCost dt 0 (-Complex.I * z * (b:ℂ) * dt) ≤ dt * (2*R*h) := by
  rw [logCost, Complex.zero_re, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
    Complex.re_mul_ofReal,generator_re]
  have hm : z.im * b ≤ R * h := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_im_le_norm z).trans hz) hb (abs_nonneg _)
      ((norm_nonneg _).trans hz)
  nlinarith [mul_le_mul_of_nonneg_right hm ht]

theorem log_noise {dt R b : ℝ} {z : ℂ} (ht : 0 ≤ dt) (hz : ‖z‖ ≤ R) :
    logCost dt (-Complex.I * z * (b:ℂ)) 0 ≤ dt * (2*R^2*b^2) := by
  simp only [logCost, Complex.zero_re, mul_zero, add_zero,generator_re,mul_pow]
  have hz' : z.im^2 ≤ R^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans hz) _
  calc
    _ = dt * (2*z.im^2*b^2) := by ring
    _ ≤ _ := by gcongr

def reading (w : ℂ) (b dt : ℝ) : ℂ :=
    -((Complex.normSq w : ℂ) + w^2) * b^2 * dt / 2

theorem log_observation (w : ℂ) (b dt : ℝ) :
    logCost dt (w * b) (reading w b dt) = 0 := by
  simp only [logCost,reading,Complex.re_mul_ofReal,Complex.div_ofNat_re,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.add_re,
    Complex.add_im, Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,pow_two]
  ring

end Monitoring.Bond