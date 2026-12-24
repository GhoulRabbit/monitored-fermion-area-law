import Monitoring.ClipFactors
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Cost of a single flip across a bipartition, and then of an arbitrary
finite ordered sequence of flips. The weights are squared amplitudes. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]
  {p q b : ℝ}

theorem two_weights (hb : 0 < b) (hu : b ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q = 1) : p^b + q^b ≤ (2:ℝ)^(1-b) := by
  have t := (Real.concaveOn_rpow hb.le hu).2
    (show p ∈ Set.Ici (0 : ℝ) from hp) (show q ∈ Set.Ici (0 : ℝ) from hq)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at t
  rw [← mul_add,← mul_add,hs,mul_one,one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)] at t
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one,div_eq_mul_inv]
  linarith only [t]

structure Split (D J : Type*) [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J] where
  L : Matrix D D ℂ
  Z : Matrix D D ℂ
  R : Matrix J J ℂ
  p : ℝ
  q : ℝ
  hp : 0 ≤ p
  hq : 0 ≤ q
  norm : p + q = 1
  left : L * Lᴴ = (p : ℂ) • (1 : Matrix D D ℂ)
  parity : Z * Zᴴ = 1
  right : R * Rᴴ = (q : ℂ) • (1 : Matrix J J ℂ)

def Split.act (s : Split D J) (M : Matrix D J ℂ) := s.L * M + s.Z * (M * s.R)

theorem Split.cost (hb : 0 < b) (hu : b ≤ 1/2) (s : Split D J) (M : Matrix D J ℂ) :
    schmidtPower (2*b) (s.act M) ≤ (2:ℝ)^(1-b) * schmidtPower (2*b) M := by
  unfold act
  refine (power_add (by linarith only [hb] : 0 < 2*b) (by linarith only [hu]) _ _).trans ?_
  have hz : s.Z * s.Zᴴ = ((1:ℝ):ℂ) • (1 : Matrix D D ℂ) := by simpa using s.parity
  rw [power_left b M s.hp s.left,power_left b _ (show (0:ℝ) ≤ 1 by norm_num) hz,
      power_right b M s.hq s.right,Real.one_rpow,one_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (two_weights hb (by linarith) s.hp s.hq s.norm) (power_nn _ _)

def evolve (M : Matrix D J ℂ) : List (Split D J) → Matrix D J ℂ
  | [] => M
  | s :: xs => s.act (evolve M xs)

theorem evolve_cost (hb : 0 < b) (hu : b ≤ 1/2) (M : Matrix D J ℂ)
    (xs : List (Split D J)) :
    schmidtPower (2*b) (evolve M xs) ≤
      ((2:ℝ)^xs.length)^(1-b) * schmidtPower (2*b) M := by
  induction xs with
  | nil => simp [evolve]
  | cons s xs ih =>
    rw [evolve,List.length_cons,pow_succ',Real.mul_rpow (by norm_num) (by positivity),
        mul_assoc]
    exact (s.cost hb hu _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Monitoring.Clip
