import Monitoring.CovMain

/-! A single trace-norm test pays for a whole Majorana row.
The input to the test may be any complex matrix. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

def moment (a : Mode k) (D : Mat k) (j : Mode k) : ℝ :=
  (chainMajorana a * chainMajorana j * D).trace.im

theorem unit_test (a : Mode k) (D : Mat k) (v : Mode k → ℝ)
    (hv : Clip.mass v = 1) :
    (∑ j, v j * moment a D j) ≤ schmidtSum D := by
  let W := chainMajorana a * realLin v
  have hu : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_mul,chain_star,real_adjoint,
      Matrix.mul_assoc,← Matrix.mul_assoc (chainMajorana a),cliff_square chain_relations,
      Matrix.one_mul,real_square,hv,Complex.ofReal_one,one_smul]
  have hc : leftContraction ((-Complex.I • W)ᴴ) := by
    rw [leftContraction,conjTranspose_conjTranspose,conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,hu,smul_smul,Complex.star_def,map_neg,Complex.conj_I,neg_neg,
      mul_neg,Complex.I_mul_I,neg_neg,one_smul,sub_self]
    exact PosSemidef.zero
  have h := schmidt_dual D hc
  rw [conjTranspose_conjTranspose,trace_mul_comm,Matrix.smul_mul,trace_smul,smul_eq_mul,
    neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] at h
  simpa only [W,realLin,lin,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Complex.im_sum,
    Complex.im_ofReal_mul,moment] using h

theorem row_cost (a : Mode k) (D : Mat k) :
    radius (moment a D) ≤ schmidtSum D := by
  let x := moment a D
  let r := radius x
  rcases (radius_nonneg x).eq_or_lt with h|h
  · exact h.symm.le.trans (schmidt_nonneg D)
  have hn : r ≠ 0 := h.ne'
  have hr : ∑ j, x j ^ 2 = r^2 := (radius_sq x).symm
  have hv : Clip.mass (fun j => x j / r) = 1 := by
    simp only [Clip.mass,div_pow,← Finset.sum_div,hr,div_self (pow_ne_zero 2 hn)]
  refine le_trans ?_ (unit_test a D _ hv)
  change r ≤ ∑ j, x j / r * x j
  simp_rw [div_mul_eq_mul_div,← pow_two,← Finset.sum_div,hr,sq,mul_div_cancel_right₀ _ hn]
  exact le_rfl

theorem sector_cost {J : Type*} [Fintype J] (a : Mode k) (D : Mat k)
    (s : J ↪ Mode k) :
    radius (fun j => moment a D (s j)) ≤ schmidtSum D := by
  refine le_trans ?_ (row_cost a D)
  apply Real.sqrt_le_sqrt
  let f := fun j => (moment a D j)^2
  change ∑ j, f (s j) ≤ ∑ j, f j
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)

theorem sector_sum {J C : Type*} [Fintype J] (a : Mode k)
    (s : J ↪ Mode k) (Z : Matrix (Occ k) E ℂ)
    (u : Finset C) (D : C → Mat k)
    (agree : ∀ j, moment a (Z * Zᴴ) (s j) = ∑ c ∈ u, moment a (D c) (s j)) :
    probabilityWeight Z * radius (fun j => corr Z a (s j)) ≤
      ∑ c ∈ u, schmidtSum (D c) := by
  rcases (Monitoring.weight_nn Z).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact Finset.sum_nonneg (fun _ _ => schmidt_nonneg _)
  have eq (j : J) : probabilityWeight Z * corr Z a (s j) = moment a (∑ c ∈ u, D c) (s j) := by
    change probabilityWeight Z * (moment a (Z * Zᴴ) (s j) / probabilityWeight Z) = _
    rw [mul_div_cancel₀ _ h.ne',agree]
    simp only [moment,Matrix.mul_sum,trace_sum,Complex.im_sum]
  have e : probabilityWeight Z * radius (fun j => corr Z a (s j)) =
      radius (fun j => moment a (∑ c ∈ u, D c) (s j)) := by
    simp only [← eq,radius,mul_pow,← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h.le]
  rw [e]
  exact (sector_cost a _ s).trans (schmidt_sum u D)

end Monitoring.Components
