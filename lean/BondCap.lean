import BondTilt

/-! Drift budgets in the Euclidean operator norm.
The Hilbertian norm is specified by its inequality on every vector. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset
variable {D : Type*} [Fintype D]

def normCap (A : Matrix D D ℂ) (h : ℝ) :=
  0 ≤ h ∧ ∀ x, squareMass (A *ᵥ x) ≤ h ^ 2 * squareMass x

theorem normCap.diagonal {A : Matrix D D ℂ} {h : ℝ} (hp : normCap A h) (x : D → ℂ) :
    |(star x ⬝ᵥ (A *ᵥ x)).re| ≤ h * squareMass x := by
  let y := A *ᵥ x
  refine (Complex.abs_re_le_norm _).trans ?_
  have hr : ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    simpa only [Pi.star_apply,norm_mul,norm_star] using
      (norm_sum_le (s:=univ) (f:=fun i => star (x i) * y i))
  apply hr.trans
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  have ht : (∑ i, ‖x i‖ * ‖y i‖) ^ 2 ≤ squareMass x * squareMass y := by
    simpa only [squareMass, Complex.normSq_eq_norm_sq] using hs
  apply le_of_sq_le_sq _ (mul_nonneg hp.1 (mass_zero_le x))
  refine ht.trans ((mul_le_mul_of_nonneg_left (hp.2 x) (mass_zero_le x)).trans_eq ?_)
  ring

theorem det_cap {A : Matrix D D ℂ} {h R : ℝ} {z : ℂ}
    (ha : Aᴴ = A) (hp : normCap A h) (hz : ‖z‖ ≤ R) (x : D → ℂ) :
    driftPair x ((-Complex.I * z) • (A *ᵥ x)) ≤
      (2 * R * h) * squareMass x := by
  rw [deterministic ha]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc (2*R)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hz)
    (by norm_num)) (hp.diagonal x) (abs_nonneg _) (by have := norm_nonneg z; linarith)

theorem noise_cap {B : Matrix D D ℂ} {b R : ℝ} {z : ℂ}
    (hb : Bᴴ = B) (hp : normCap B b) (hz : ‖z‖ ≤ R) (x : D → ℂ) :
    driftPair x ((-(z^2)/2) • (B *ᵥ (B *ᵥ x))) +
      squareMass ((-Complex.I * z) • (B *ᵥ x)) ≤
      (2 * R^2 * b^2) * squareMass x := by
  rw [noisy hb, mul_assoc (2*R^2)]
  have hsq : z.im^2 ≤ R^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans hz) 2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (hp.2 x)
    (mass_zero_le _) (by positivity)

end Monitoring.Bond