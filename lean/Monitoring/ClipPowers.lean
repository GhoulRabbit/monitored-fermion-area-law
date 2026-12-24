import Monitoring.ClipCost
import Monitoring.SchmidtHom
import Monitoring.ClipIntegral

/-! The rectangular trace-power inequality, including the trace norm endpoint.
The argument applies on either side of a finite bipartition, with zero singular
values included. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D] {b : ℝ}

def schmidtPower (b : ℝ) (M : Matrix D J ℂ) := ∑ i, singular M i ^ b

theorem power_nn (b : ℝ) (M : Matrix D J ℂ) : 0 ≤ schmidtPower b M :=
  sum_nonneg (fun i _ => Real.rpow_nonneg (singular_nn M i) b)

theorem power_one (M : Matrix D J ℂ) : schmidtPower 1 M = schmidtSum M := by
  simp only [schmidtPower,Real.rpow_one,schmidt_spectrum,singular]

theorem power_add (hb : 0 < b) (hu : b ≤ 1) (M N : Matrix D J ℂ) :
    schmidtPower b (M+N) ≤ schmidtPower b M + schmidtPower b N := by
  rcases hu.eq_or_lt with rfl|hlt
  · simp only [power_one]
    exact schmidt_add M N
  · exact powers_of_caps hb hlt (singular_nn (M+N)) (singular_nn M) (singular_nn N)
      (fun _ ht => cap_add M N ht.le)

theorem singular_sq (M : Matrix D J ℂ) (i : D) :
    singular M i ^ 2 = (posSemidef_self_mul_conjTranspose M).1.eigenvalues i :=
  Real.sq_sqrt ((posSemidef_self_mul_conjTranspose M).eigenvalues_nonneg i)

theorem power_eq (b : ℝ) (M : Matrix D J ℂ) :
    schmidtPower (2*b) M =
      ∑ i, (posSemidef_self_mul_conjTranspose M).1.eigenvalues i ^ b := by
  apply sum_congr rfl
  intro i _
  rw [Real.rpow_mul (singular_nn M i),Real.rpow_two,singular_sq]

theorem power_zero (hb : 0 < b) :
    schmidtPower b (0 : Matrix D J ℂ) = 0 := by
  have e : schmidtSum (0 : Matrix D J ℂ) = 0 := schmidt_zero_matrix
  rw [← power_one,schmidtPower] at e
  simp only [Real.rpow_one] at e
  have hs := (sum_eq_zero_iff_of_nonneg (fun i _ => singular_nn (0 : Matrix D J ℂ) i)).mp e
  exact sum_eq_zero fun i hi => by rw [hs i hi,Real.zero_rpow hb.ne']

theorem power_sum (hb : 0 < b) (hu : b ≤ 1) {ι : Type*} (s : Finset ι)
    (M : ι → Matrix D J ℂ) :
    schmidtPower b (∑ i ∈ s, M i) ≤ ∑ i ∈ s, schmidtPower b (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [power_zero hb]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (power_add hb hu _ _).trans (add_le_add le_rfl ih)

end Monitoring.Clip
