import TwistScale
import FlipCost
import SectorBorn
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real
variable {k : ℕ} {J : Type*} [Fintype J] {r : ℝ}

theorem lower_pow (n : ℕ) (d : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    (2/3*n + (1-d)) * exp d ≤ (1+r⁻¹)^n := by
  have hh : exp (2/3) ≤ 1+r⁻¹ := by
    have h : exp (2/3) ≤ 2 := by
      rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
      linarith [Real.log_two_gt_d9]
    linarith [(one_le_inv₀ hr).mpr hu]
  calc
    _ ≤ exp (2/3*n-d) * exp d := by
      gcongr
      linarith [add_one_le_exp (2/3*n-d)]
    _ = exp (2/3)^n := by rw [← exp_add, sub_add_cancel, mul_comm, exp_nat_mul]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hh _

theorem tangent_bound (U : Oriented k) (Y : Matrix (Occ k) J ℂ)
    (hy : 0 < probabilityWeight Y) (d : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    (2/3 * excitations U Y + (1-d)) * exp d ≤ gen U Y r⁻¹ := by
  let p := probabilities U (Clip.normalize Y)
  have hs : (∑ B, p B) = 1 := (probabilities_sum _ _).trans (normalize_one hy)
  have hx : excitations U Y = ∑ B, B.card * p B := by
    rw [excitations, Finset.sum_div]
    refine sum_congr rfl fun B _ => ?_
    dsimp only [p]
    rw [Clip.normalize, row_factor, scale_sq, div_eq_mul_inv]
    ring
  rw [hx, show 1-d = (1-d) * ∑ B, p B by rw [hs, mul_one], Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine sum_le_sum fun B _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (lower_pow B.card d hr hu) (show 0 ≤ p B from Clip.weight_nn _))
  dsimp only [p]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Matrix (Occ k) J ℂ} {t : Ω → Data k}

theorem occupation_mean (hm : entrywise M) (ht : Measurable t)
    (hy : ∀ᵐ ω ∂P, 0 < probabilityWeight (M ω))
    (hr : 0 < r) (hu : r ≤ 1)
    (hi : Integrable (fun ω => gen (t ω).1 (M ω) r⁻¹) P)
    (he : (∫ ω, gen (t ω).1 (M ω) r⁻¹ ∂P) ≤ exp (6*k*r)) :
    (∫ ω, excitations (t ω).1 (M ω) ∂P) ≤ 9*k*r := by
  let d : ℝ := 6*k*r
  have hp := (matrix_entries ht.fst).adjoint.product hm
  have hq (I : Occ k) : Measurable (fun ω => probabilities (t ω).1 (M ω) I) :=
    Finset.measurable_sum _ fun j _ => (hp I j).norm.pow_const 2
  have hf : Measurable (fun ω => excitations (t ω).1 (M ω)) :=
    (Finset.measurable_sum _ fun I _ => (hq I).const_mul (I.card:ℝ)).div
      (measurable_weight hm)
  have hI : Integrable (fun ω => excitations (t ω).1 (M ω)) P := by
    refine (integrable_const (k:ℝ)).mono' hf.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (excitation_nn _ _)]
      exact excitation_le _ _
  have h := (integral_mono_ae (((hI.const_mul (2/3:ℝ)).add
    (integrable_const (1-d))).mul_const (exp d)) hi
    (hy.mono fun ω hw => tangent_bound (t ω).1 (M ω) hw d hr hu)).trans he
  simp only [Pi.add_apply] at h
  rw [integral_mul_const, integral_add (hI.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, show P.real Set.univ = 1 by simp [Measure.real], one_smul] at h
  have h' := le_of_mul_le_mul_right (h.trans (one_mul (exp d)).symm.le) (exp_pos d)
  dsimp [d] at h'
  linarith

end Monitoring.Twist
