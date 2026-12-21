import Monitoring.Excitations

open Real Finset MeasureTheory
noncomputable section
namespace Monitoring

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {r b : ℝ}

lemma real_penalty (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1) :
    log (1 + penalty b (1+r⁻¹) 1) ≤ 2*r^b := by
  have h : 0 < 1-b := by linarith
  have e : 0 < 1+r⁻¹ := by positivity
  have x : 1^2 / (1+r⁻¹) ≤ r := by
    rw [div_le_iff₀ e, mul_add, mul_inv_cancel₀ hr.ne']
    linarith
  have y : b ≤ b/(1-b) := (le_div_iff₀ h).mpr (by nlinarith [sq_nonneg b])
  have f := log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg one_pos (penalty_nonneg (b:=b) e 1))
  apply le_trans (show log (1 + penalty b (1+r⁻¹) 1) ≤ penalty b (1+r⁻¹) 1 by linarith)
  unfold penalty
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (rpow_le_rpow (by positivity) x (by positivity : 0 ≤ b/(1-b))).trans
    (rpow_le_rpow_of_exponent_ge hr hr' y)

theorem boosted_loss (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1) (p : Finset ι → ℝ)
    (hp : ∀ J, 0 ≤ p J) (unit : ∑ J, p J = 1) (hl : 0 < loss b p) :
    log (loss b p)/(1-b) ≤
      b/(1-b)*log (tilted p (1+r⁻¹)) + 2*Fintype.card ι*r^b := by
  have h : b < 1 := by linarith
  have d := sub_pos.mpr h
  have he : 0 < 1+r⁻¹ := by positivity
  have ht := weight_positive he hp unit
  have f := log_le_log hl (tilt_all (fun _ : ι => 1) p p
    (fun J => by simp) hp he hb h ht)
  have z : 0 < 1+penalty b (1+r⁻¹) 1 :=
    add_pos_of_pos_of_nonneg one_pos (penalty_nonneg he _)
  rw [prod_const, card_univ, log_mul (by positivity) (by positivity),
    log_rpow ht, log_rpow (by positivity), log_pow] at f
  apply (div_le_div_of_nonneg_right f d.le).trans
  rw [add_div, mul_div_cancel_left₀ _ d.ne', div_mul_eq_mul_div b]
  exact add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (real_penalty hb hb' hr hr')
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))).trans_eq (by ring))

theorem mean_excess (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1)
    (S G : Ω → ℝ) (finS : Integrable S P) (finG : Integrable G P)
    (p : Ω → Finset ι → ℝ) (hp : ∀ᵐ ω ∂P, ∀ B, 0 ≤ p ω B)
    (unit : ∀ᵐ ω ∂P, ∑ B, p ω B = 1)
    (positive : ∀ᵐ ω ∂P, 0 < loss b (p ω))
    (fin : Integrable (fun ω => tilted (p ω) (1+r⁻¹)) P)
    (fin' : Integrable (fun ω => log (tilted (p ω) (1+r⁻¹))) P)
    (moment : (∫ ω, tilted (p ω) (1+r⁻¹) ∂P) ≤ exp (6*Fintype.card ι*r))
    (schmidt : ∀ᵐ ω ∂P, S ω ≤ G ω + log (loss b (p ω))/(1-b)) :
    (∫ ω, S ω ∂P) ≤ (∫ ω, G ω ∂P) + 8*Fintype.card ι*r^b := by
  let a := b/(1-b)
  let y := 2*Fintype.card ι*r^b
  let g := fun ω => log (tilted (p ω) (1+r⁻¹))
  have hg : Integrable (fun ω => a*g ω) P := fin'.const_mul a
  have hy : Integrable (fun _ : Ω => y) P := integrable_const _
  have hs : Integrable (fun ω => a*g ω + y) P := hg.add hy
  have pos : ∀ᵐ ω ∂P, 0 < tilted (p ω) (1+r⁻¹) := by
    filter_upwards [hp, unit] with ω w h
    exact weight_positive (by positivity) w h
  have m := mean_log_le (exp_pos _) pos fin fin' moment
  rw [log_exp] at m
  have ha : 0 ≤ a := div_nonneg hb.le (by linarith)
  have ha' : a ≤ 1 := (div_le_one (by linarith : 0 < 1-b)).mpr (by linarith)
  have bound : a*(∫ ω, g ω ∂P) ≤ 6*Fintype.card ι*r^b :=
    (mul_le_mul_of_nonneg_left m ha).trans
      ((mul_le_of_le_one_left (by positivity) ha').trans
        (mul_le_mul_of_nonneg_left (self_le_rpow_of_le_one hr.le hr' (by linarith)) (by positivity)))
  calc
    _ ≤ ∫ ω, G ω + (a*g ω + y) ∂P := by
      apply integral_mono_ae finS (finG.add (hg.add hy))
      filter_upwards [hp,unit,positive,schmidt] with ω hw u z e
      exact e.trans (add_le_add le_rfl (boosted_loss hb hb' hr hr' _ hw u z))
    _ ≤ _ := by
      rw [integral_add finG hs, integral_add hg hy, integral_const_mul, integral_const]
      simp [y]
      linarith

end Monitoring
