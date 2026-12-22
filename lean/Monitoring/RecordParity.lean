import Monitoring.FreshRecords
import Monitoring.Flag

/-! Local parity sectors and their trace norm contractions. -/
noncomputable section
namespace Monitoring
open Matrix
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]

omit [DecidableEq J] in
theorem schmidt_gram {A B : Matrix D J ℂ} (h : A * Aᴴ = B * Bᴴ) :
    schmidtSum A = schmidtSum B := by
  have e : leftRoot A = leftRoot B := by
    apply (leftRoot_psd A).eq_sqrt_of_sq_eq (posSemidef_self_mul_conjTranspose _)
    rw [pow_two,leftRoot_sq,h]
  rw [schmidtSum,schmidtSum,e]

theorem schmidt_column_gram {A B : Matrix D J ℂ} (h : Aᴴ * A = Bᴴ * B) :
    schmidtSum A = schmidtSum B := by
  rw [← schmidt_transpose A,← schmidt_transpose B]
  apply schmidt_gram
  rw [adj_transpose,adj_transpose,← transpose_mul,← transpose_mul,h]

theorem schmidt_diagonal_scale {r : ℝ} (hr : 0 ≤ r) {d : D → ℂ}
    (hd : ∀ i, ‖d i‖ = r) (M : Matrix D J ℂ) :
    schmidtSum (diagonal d * M) = r * schmidtSum M := by
  have h (i : D) : star (d i) * d i = (r:ℂ) * r := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hd,
      pow_two,Complex.ofReal_mul]
  rw [← schmidt_smul_nn r hr]
  apply schmidt_column_gram
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [conjTranspose_apply,diagonal_mul,smul_apply,smul_eq_mul,
    star_mul',Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro k _
  have e := h k
  rw [Complex.star_def] at e
  linear_combination (norm := ring) ((starRingEnd ℂ) (M k i) * M k j) * e

omit [Fintype D] [DecidableEq D] in
def parityBlock (p : D → Bool) (odd : Bool) (M : Matrix D D ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => if decide (p i ≠ p j) = odd then M i j else 0

theorem parity_halves (p : D → Bool) (odd : Bool) (M : Matrix D D ℂ) :
    parityBlock p odd M =
      ((1/2 : ℝ) : ℂ) • (if odd then M - parityUnit p * M * parityUnit p
        else M + parityUnit p * M * parityUnit p) := by
  ext i j
  cases odd <;> cases ei : p i <;> cases ej : p j <;>
    simp [parityBlock,ei,ej,parityUnit,diagonal_mul,mul_diagonal] <;> ring

theorem parity_price (p : D → Bool) (odd : Bool) (M : Matrix D D ℂ) :
    schmidtSum (parityBlock p odd M) ≤ schmidtSum M := by
  have h : schmidtSum (parityUnit p * M * parityUnit p) = schmidtSum M := by
    rw [← schmidt_transpose,transpose_mul,show (parityUnit p)ᵀ = parityUnit p from
      diagonal_transpose _,schmidt_left_iso _ _ (parity_iso p),schmidt_transpose,
      schmidt_left_iso _ _ (parity_iso p)]
  rw [parity_halves,schmidt_smul_nn _ (by norm_num)]
  split
  · linarith [schmidt_sub M (parityUnit p * M * parityUnit p)]
  · linarith [schmidt_add M (parityUnit p * M * parityUnit p)]

end Monitoring
