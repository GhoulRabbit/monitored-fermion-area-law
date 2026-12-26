import RefineEulerPulse

/-! # A block of all stochastic channels on one interval. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ} {rs : List (ℝ × Fin k)}

namespace RecordPair

def affine (D : J → Channel k) (u v : ℝ) : RecordPair k where
  Space := J → ℝ
  law := Measure.pi fun _ : J => white
  fine := word (coordinate (fun j x => (D j).pulse u v (whiteStep (v-u) x))) (order J)
  coarse := word (coordinate (fun j x => (D j).euler u v (whiteStep (v-u) x))) (order J)

def nearEuler (p : RecordPair k) (e : ℝ) := AlmostPaired p.law p.fine p.coarse e

def coeff (D : J → Channel k) := dim k ^ 2 * ∑ j, 4 * (D j).bound^2

theorem affine_estimate (D : J → Channel k) (h : u ≤ v) :
    (affine D u v).nearEuler (Real.exp (coeff D * (v-u)^2) - 1) := by
  have ha (j : J) : AlmostPaired white
      (fun x => (D j).pulse u v (whiteStep (v-u) x))
      (fun x => (D j).euler u v (whiteStep (v-u) x))
      (4 * (D j).bound^2 * (v-u)^2) :=
    ito_estimate (sub_nonneg.mpr h) ((D j).coeff u v) (D j).w (D j).a
  have hc := almost_word ha (order_nodup J)
  rw [cost_all _ (order_nodup J) (fun i => by simp [order]),← Finset.sum_mul,← mul_assoc] at hc
  exact hc

theorem exp_multiple (k : ℕ) (z : ℝ) :
    1 + dim k ^ 2 * (Real.exp z - 1) ≤ Real.exp (dim k ^ 2 * z) := by
  have h := one_add_mul_le_pow (a:=Real.exp z - 1) (by linarith [Real.exp_pos z])
    (Fintype.card (Occ k)^2)
  rw [show 1 + (Real.exp z - 1) = Real.exp z by ring,← Real.exp_nat_mul,Nat.cast_pow] at h
  exact h

theorem nearEuler.step {p : RecordPair k}
    (h : p.nearEuler (Real.exp e - 1)) (D : J → Channel k)
    (hu : u ≤ v) (hw : v-u ≤ δ) :
    (p.append (affine D u v)).nearEuler
      (Real.exp (e + eulerCost D * δ * (v-u)) - 1) := by
  have hp := AlmostPaired.prod h (affine_estimate D hu)
  apply hp.mono
  rw [Real.exp_add e]
  have hc : 0 ≤ coeff D := by unfold coeff; positivity
  have hh := exp_multiple k (coeff D * (v-u)^2)
  have hr : dim k ^ 2 * (coeff D * (v-u)^2) ≤ eulerCost D * δ * (v-u) := by
    change _ ≤ (dim k ^ 2 * coeff D) * δ * (v-u)
    rw [pow_two (v-u),← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (mul_nonneg (sq_nonneg _) hc)) (sub_nonneg.mpr hu)
  have hx := hh.trans (Real.exp_le_exp.mpr hr)
  linarith only [mul_le_mul_of_nonneg_left hx (Real.exp_pos e).le]

theorem nearEuler.read {p : RecordPair k} (h : p.nearEuler e) (i : Fin k) :
    (p.append (ringAt i)).nearEuler e := by
  have ha := AlmostPaired.prod h (almost_self (Bond.jump_complete i))
  simp only [mul_zero,add_zero] at ha
  exact ha

end RecordPair

end Monitoring.Refine
