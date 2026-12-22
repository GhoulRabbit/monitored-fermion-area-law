import Monitoring.LabelCost

/-! Basic estimates for finite sums of marked maps. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder
variable {D J I : Type*} [Fintype D] [Fintype J] [DecidableEq D]

theorem schmidt_smul_nn (t : ℝ) (ht : 0 ≤ t) (M : Matrix D J ℂ) :
    schmidtSum ((t:ℂ) • M) = t * schmidtSum M := by
  apply le_antisymm
  · obtain ⟨V,hV,_,he⟩ := polar_witness ((t:ℂ) • M)
    have e := mul_le_mul_of_nonneg_left (schmidt_dual M hV) ht
    unfold schmidtSum
    rw [← he,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact e
  · obtain ⟨V,hV,_,he⟩ := polar_witness M
    have e := schmidt_dual ((t:ℂ) • M) hV
    rw [Matrix.smul_mul,he,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at e
    exact e

theorem schmidt_smul_real (t : ℝ) (M : Matrix D J ℂ) :
    schmidtSum ((t:ℂ) • M) = |t| * schmidtSum M := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht,schmidt_smul_nn _ ht]
  · have h := schmidt_smul_nn (-t) (neg_nonneg.mpr ht) M
    rwa [Complex.ofReal_neg,neg_smul,schmidt_neg,← abs_of_nonpos ht] at h

theorem schmidt_phase {t : ℂ} (ht : star t * t = 1) (M : Matrix D J ℂ) :
    schmidtSum (t • M) = schmidtSum M := by
  have h : (diagonal (fun _ : D => t))ᴴ * diagonal (fun _ => t) = 1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    apply congrArg diagonal
    exact funext fun _ => ht
  have e : diagonal (fun _ : D => t) * M = t • M := by ext; simp
  rw [← e,schmidt_left_iso _ _ h]

theorem schmidt_zero_matrix : schmidtSum (0 : Matrix D J ℂ) = 0 := by
  simpa using schmidt_smul_nn 0 (le_refl _) (0 : Matrix D J ℂ)

theorem schmidt_sum (s : Finset I) (M : I → Matrix D J ℂ) :
    schmidtSum (∑ i ∈ s, M i) ≤ ∑ i ∈ s, schmidtSum (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schmidt_zero_matrix]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (schmidt_add _ _).trans (add_le_add le_rfl ih)

end Monitoring
