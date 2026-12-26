import TwistGrid

/-! Convert M full slabs into elapsed physical time. The decay
constants expose the factor from the last, possibly shorter slab. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector MeasureTheory Real Covariance Components Twist

def scaleDecay (β a : ℝ) := a*signedScale*β/3
def cutConstant (β : ℝ) :=
  coefficient β * (signedDiscount^exponent β / (1-signedDiscount^exponent β))
def timeConstant (β : ℝ) :=
  (coefficient β + (9:ℝ)^β * prefactor β + 8) * exp (signedScale*β/6)

variable {β a t : ℝ} {M m n : ℕ}

theorem decay_pos (ha : 0 < a) (hb : 0 < β) : 0 < scaleDecay β a :=
  div_pos (mul_pos (mul_pos ha signedScale_pos) hb) (by norm_num)

theorem constants_pos (hb : 0 < β) : 0 < cutConstant β ∧ 0 < timeConstant β := by
  have hz : 0 < signedDiscount := by norm_num [signedDiscount]
  have hz' : signedDiscount < 1 := by norm_num [signedDiscount]
  have hx := Real.rpow_lt_one hz.le hz' (exponent_mem hb).1
  have hc := coefficient_pos hb
  have hp := prefactor_pos hb
  exact ⟨mul_pos hc (div_pos (by positivity) (sub_pos.mpr hx)),
    mul_pos (by positivity) (exp_pos _)⟩

theorem slab_discount (hb : 0 < β) (hu : β ≤ 1/2) (M : ℕ) :
    (signedDiscount^M)^exponent β ≤ exp (-(M:ℝ)*signedScale/6)^β := by
  rw [signedDiscount_eq,← Real.exp_nat_mul,← Real.exp_mul,← Real.exp_mul,
    Real.exp_le_exp,exponent,min_eq_right (show 2*β ≤ 1 by linarith)]
  have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg M) signedScale_pos.le) hb.le
  linarith

theorem elapsed (hb : 0 < β) (ht : 2*a*t ≤ (M:ℝ)+1) :
    exp (-(M:ℝ)*signedScale/6)^β ≤ exp (signedScale*β/6)*exp (-scaleDecay β a*t) := by
  rw [← Real.exp_mul,← exp_add,exp_le_exp,scaleDecay]
  linarith [mul_le_mul_of_nonneg_right ht (mul_pos signedScale_pos hb).le]

theorem elapsed_bound (hb : 0 < β) (hu : β ≤ 1/2) (ht : 2*a*t ≤ (M:ℝ)+1) :
    coefficient β * (signedDiscount^exponent β / (1-signedDiscount^exponent β) +
      m * (signedDiscount^M)^exponent β) +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * exp (-(M:ℝ)*signedScale/6)^β ≤
    cutConstant β + timeConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t) := by
  let x := exp (signedScale*β/6)*exp (-scaleDecay β a*t)
  have he := elapsed hb ht
  have hc := coefficient_pos hb
  have hp := prefactor_pos hb
  have hmn : (m:ℝ) ≤ ((m+n:ℕ):ℝ) := by simp
  calc
    _ ≤ coefficient β * (signedDiscount^exponent β / (1-signedDiscount^exponent β) +
      ((m+n:ℕ):ℝ) * x) + ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * x := by
      have hz : 0 < signedDiscount := by norm_num [signedDiscount]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul hmn ((slab_discount hb hu M).trans he) (by positivity) (by positivity))) hc.le)
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by unfold x cutConstant timeConstant; ring

variable {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] [Inhabited F] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {l : List (Fin (m+n))} {α : ℝ}
    {Z : ℕ → Ω → Mat (m+n)}

theorem grid.elapsed {Y : Matrix (Occ (m+n)) J ℂ} {C' F' : Type*} [Fintype F'] [Inhabited F']
    (h : grid ξ Z K) (hk : entrywise K) (hc : ∀ j, Sector.complete ξ (Z j))
    (hw : words ξ Z)
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (ht : 2*a*t ≤ (M:ℝ)+1)
    (layers : ∀ j, (E j).layers (D j) ξ signedScale signedScale)
    (sites : ∀ j i, spatial C' F' ξ (fun ω => Z j ω * Y) signedDiscount signedDiscount (signedDiscount^M) i) :
    let β := min α (1/2)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      cutConstant β + timeConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t) := by
  exact (h.signed hk hc hw E D hy hp hl hall layers sites).trans
    (elapsed_bound (lt_min hp (by norm_num)) (min_le_right _ _) ht)

end Monitoring.Approximation