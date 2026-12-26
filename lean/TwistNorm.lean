import TwistSum
import ClipNorm

/-! The signed pairing is dominated by the two Hilbert norms. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*}

theorem abs_wgt (q a b : Occ k) : |wgt q a b| ≤ 1 := by
  unfold wgt
  split
  · simp [sign, abs_pow]
  · simp

theorem term_le (q : Occ k) (X Y : Twin k J) (a b : Occ k × J) :
    term q X Y a b ≤ ‖X a b‖ * ‖Y a b‖ := by
  refine (le_abs_self _).trans ?_
  rw [term, abs_mul]
  calc
    _ ≤ 1 * ‖star (X a b) * Y a b‖ :=
      mul_le_mul (abs_wgt _ _ _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
    _ = _ := by rw [one_mul,norm_mul,norm_star]

variable [Fintype J]

theorem pair_le (q : Occ k) (X Y : Twin k J) :
    pair q X Y ≤ Real.sqrt (probabilityWeight X) * Real.sqrt (probabilityWeight Y) := by
  rw [Clip.weight_rows, Clip.weight_rows]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _
    (fun _ => Clip.weight_nn _) (fun _ => Clip.weight_nn _))
  apply sum_le_sum
  intro a _
  unfold Clip.weight
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))
  apply sum_le_sum
  intro b _
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact term_le q X Y a b

theorem sqrt_le_schmidt {D : Type*} [Fintype D] [DecidableEq D] (M : Matrix D J ℂ) :
    Real.sqrt (probabilityWeight M) ≤ schmidtSum M := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨schmidt_nonneg _,?_⟩
  rw [weight_sum,schmidt_spectrum]
  refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _))
  apply sum_le_sum
  intro i _
  change coefficients M i ≤ Real.sqrt (coefficients M i) ^ 2
  rw [Real.sq_sqrt (coefficients_nn _ _)]

end Monitoring.Twist
