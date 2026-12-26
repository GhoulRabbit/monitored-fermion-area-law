import BondAnalytic
import BondMoment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact exponential factors for a deterministic bond, a stochastic
bond, and an on-site channel. The same parameter is used for every
appearance of a given edge in the grid. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Function
variable {D I : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]
    {l : List I} {R dt c : ℝ} {U : Matrix D D ℂ}

theorem rotate_entry (U : Matrix D D ℂ) (d : D → ℂ) (a b : D) :
    rotate U d a b = ∑ j, U a j * d j * Uᴴ j b := by
  simp only [rotate, Matrix.mul_apply,diagonal_apply]
  simp

theorem gate_block (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (ht : 0 ≤ dt) {u v : (I → ℂ) → D → ℂ}
    (hd : ∀ i ∈ l, ∀ y : I → ℂ, ∀ j,
      Differentiable ℂ (fun z => u (update y i z) j) ∧
      Differentiable ℂ (fun z => v (update y i z) j))
    (hc : ∀ y, (∀ i ∈ l, ‖y i‖ ≤ R) → ∀ j, logCost dt (u y j) (v y j) ≤ c) :
    AnalyticBlock white l R (fun y => gate U dt (u y) (v y)) c := by
  refine ⟨?_,?_,?_,fun y hy => gate_bound hu hv ht (hc y hy)⟩
  · intro y a b
    simp only [gate,rotate_entry]
    apply Finset.measurable_sum
    intro j _
    exact (measurable_const.mul (show Continuous (fun x =>
      sample dt (u y j) (v y j) x) by unfold sample whiteStep; fun_prop).measurable).mul
      measurable_const
  · intro i hi y a b
    simp only [gate,rotate_entry]
    apply Finset.measurable_sum
    intro j _
    obtain ⟨ha,hb⟩ := hd i hi y j
    have hw : Continuous (fun p : ℂ × ℝ => (whiteStep dt p.2 : ℂ)) := by
      unfold whiteStep
      fun_prop
    exact (measurable_const.mul
      ((((ha.continuous.comp continuous_fst).mul hw).add
         (hb.continuous.comp continuous_fst)).cexp.measurable)).mul measurable_const
  · intro i hi y x a b
    simp only [gate,rotate_entry]
    apply Differentiable.sum
    intro j _
    obtain ⟨ha,hb⟩ := hd i hi y j
    exact ((((ha.mul_const (whiteStep dt x : ℂ)).add hb).cexp).const_mul _).mul_const _

theorem diff_coordinate (y : I → ℂ) (i e : I) :
    Differentiable ℂ (fun z => update y i z e) := by
  by_cases h : e = i
  · subst e
    simp only [update_self]
    exact differentiable_id
  simp only [update_of_ne h]
  exact differentiable_const _

def drive (U : Matrix D D ℂ) (b : D → ℝ) (dt : ℝ) (e : I) (y : I → ℂ) :=
    gate U dt 0 (fun j => -Complex.I * y e * (b j:ℂ) * dt)

def kick (U : Matrix D D ℂ) (b : D → ℝ) (dt : ℝ) (e : I) (y : I → ℂ) :=
    gate U dt (fun j => -Complex.I * y e * (b j:ℂ)) 0

theorem drive_block (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (ht : 0 ≤ dt)
    {h : ℝ} {b : D → ℝ} (hb : ∀ j, |b j| ≤ h) {e : I} (he : e ∈ l) :
    AnalyticBlock white l R (drive U b dt e) (dt * (2*R*h)) := by
  refine gate_block (u:=fun _ => 0)
    (v:=fun y j => -Complex.I * y e * (b j:ℂ) * dt) hu hv ht ?_
    (fun _ hy j => log_det ht (hy _ he) (hb j))
  intro i _ y j
  exact ⟨differentiable_const _,(((diff_coordinate y i e).const_mul _).mul_const _).mul_const _⟩

theorem kick_block (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (ht : 0 ≤ dt)
    {h : ℝ} {b : D → ℝ} (hb : ∀ j, |b j| ≤ h) {e : I} (he : e ∈ l) :
    AnalyticBlock white l R (kick U b dt e) (dt * (2*R^2*h^2)) := by
  refine gate_block (v:=fun _ => 0)
    (u:=fun y j => -Complex.I * y e * (b j:ℂ)) hu hv ht ?_ ?_
  · intro i _ y j
    exact ⟨((diff_coordinate y i e).const_mul _).mul_const _,differentiable_const _⟩
  intro y hy j
  apply (log_noise ht (hy _ he)).trans
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
  rw [sq_abs] at hsq
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) ht

theorem reading_bound (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (ht : 0 ≤ dt)
    (w : ℂ) (b : D → ℝ) :
    vectorBound white (gate U dt (fun j => w * b j) (fun j => reading w (b j) dt)) 1 := by
  simpa only [Real.exp_zero] using gate_bound (u:=fun j => w * b j)
    (v:=fun j => reading w (b j) dt) hu hv ht (fun j => (log_observation w (b j) dt).le)

end Monitoring.Bond