import RefinePulse

/-!
# Deterministic control error for noncommuting Hamiltonians

The basis overlap carries the spectral difference. This keeps the
estimate uniform across eigenvalue crossings and repeated eigenvalues.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {U V : Mat k} {t B : ℝ} {b c : Occ k → ℝ}

def generator (U : Mat k) (b : Occ k → ℝ) :=
  Bond.rotate U (fun i => (b i:ℂ))

def size (A : Mat k) := ∑ j, ∑ i, ‖A i j‖

theorem size_nonneg (A : Mat k) : 0 ≤ size A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem basis_entry (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1)
    (A : Mat k) (i j : Occ k) : ‖(Uᴴ * A * V) i j‖ ≤ size A := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul,norm_mul,norm_star]
  exact (mul_le_of_le_one_right (by positivity) (unit_entry hv z j)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (unit_entry hu a i))

theorem generator_diff (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (b c : Occ k → ℝ) :
    Uᴴ * (generator U b - generator V c) * V =
      diagonal (fun i => (b i:ℂ)) * (Uᴴ * V) - (Uᴴ * V) * diagonal (fun i => (c i:ℂ)) := by
  unfold generator Bond.rotate
  rw [Matrix.mul_sub,Matrix.sub_mul]
  congr 1
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc,hv,Matrix.mul_one]

theorem overlap_control (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1)
    (hv : Vᴴ * V = 1) (hv' : V * Vᴴ = 1) (b c : Occ k → ℝ) (i j : Occ k) :
    ‖(Uᴴ * V) i j‖ * |c j - b i| ≤ size (generator U b - generator V c) := by
  have hh := basis_entry hu' hv' (generator U b - generator V c) i j
  rw [generator_diff hu hv,Matrix.sub_apply,diagonal_mul,mul_diagonal,
    mul_comm _ ((Uᴴ * V) i j), ← mul_sub,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at hh
  exact hh

def variation (U V : Mat k) (t : ℝ) (w : ℂ) (a B : ℝ) (b c : Occ k → ℝ) :=
  dim k ^ 2 * (rate w a (2*B) * size (generator U b - generator V c) * t)

set_option maxHeartbeats 590000 in
theorem spectral_pair (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1)
    (hv : Vᴴ * V = 1) (hv' : V * Vᴴ = 1) (ht : 0 ≤ t) (w : ℂ) (a : ℝ)
    (hb : ∀ i, |b i| ≤ B) (hc : ∀ i, |c i| ≤ B) :
    Paired white (spectral U t w a b) (spectral V t w a c) (variation U V t w a B b c) := by
  refine paired_rotations (p:=fun x i => response w a (b i) t x)
    (q:=fun x j => response w a (c j) t x) hu' hv'
    (spectral_complete hu hu' ht w a b) (spectral_complete hv hv' ht w a c)
    (fun i j => (mixed_mean ht w a (b i) (c j)).1) (fun i j => ?_)
  rw [(mixed_mean ht w a (b i) (c j)).2]
  have hh : |c j - b i| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hc j) (hb i))
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb i)
  have hr : 0 ≤ rate w a (2*B) := by unfold rate; positivity
  apply (mul_le_mul_of_nonneg_left (drift_mean ht w a _ hh) (norm_nonneg _)).trans
  rw [← mul_assoc,← mul_assoc,mul_comm _ (rate w a (2*B)),mul_assoc (rate w a (2*B))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (overlap_control hu hu' hv hv' b c i j) hr) ht

end Monitoring.Refine
