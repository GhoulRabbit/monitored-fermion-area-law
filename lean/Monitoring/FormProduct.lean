import Monitoring.FormOrthogonal

/-! Occupation-diagonal matrices and their inverses act on the Majorana span. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

def weight (r : Fin k → ℂ) : Mat k :=
  diagonal fun a => ∏ j ∈ a, r j

theorem partial_regular (r : Fin k → ℂ) (hr : ∀ j, r j ≠ 0) (S : Finset (Fin k)) :
    regular (diagonal fun a : Occ k => ∏ j ∈ S, if j ∈ a then r j else 1) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty,diagonal_one] using (regular_one (k := k))
  | @insert i s hi ih =>
    have h := (regular_readout i (one_ne_zero : (1 : ℂ) ≠ 0) (hr i)).mul ih
    rw [twoValues,diagonal_mul_diagonal] at h
    simpa only [Finset.prod_insert hi] using h

theorem weight_regular (r : Fin k → ℂ) (hr : ∀ j, r j ≠ 0) : regular (weight r) := by
  have h := partial_regular r hr univ
  simpa [weight,← Finset.prod_filter] using h

theorem weight_inv (r : Fin k → ℂ) (hr : ∀ j, r j ≠ 0) :
    weight r * weight (fun j => (r j)⁻¹) = 1 := by
  rw [weight,weight,diagonal_mul_diagonal]
  have h (a : Occ k) : (∏ i ∈ a, r i) * (∏ i ∈ a, (r i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hr i)
  simp only [h,diagonal_one]

theorem moves_scale {A : Mat k} (h : moves A) (s : ℂ) : moves (s • A) := by
  intro X hx
  obtain ⟨Y,hy,e⟩ := h _ hx
  exact ⟨Y,hy,by rw [smul_mul_assoc,e,mul_smul_comm]⟩

end Monitoring.Frame
