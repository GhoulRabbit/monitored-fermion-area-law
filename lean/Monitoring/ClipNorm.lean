import Monitoring.ClipOutput

/-! Born normalization of a purification and invariance of its mass under
the reshaping that places the auxiliary factor on the complement. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame
variable {D J : Type*} [Fintype D] [Fintype J] {m n k : ℕ} {b : ℝ}

theorem weight_rows (X : Matrix D J ℂ) :
    probabilityWeight X = ∑ i, weight (fun j => X i j) := by
  rw [probabilityWeight,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Matrix.diag_apply,mul_apply,Complex.re_sum,weight]
  refine sum_congr rfl ?_
  intro j _
  rw [conjTranspose_apply,mul_comm,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem block_weight (X : Matrix (Occ (m+n)) J ℂ) :
    probabilityWeight (block m n X) = probabilityWeight X := by
  rw [weight_rows,weight_rows,← Equiv.sum_comp (merge m n),Fintype.sum_prod_type]
  simp only [weight,block,of_apply,Fintype.sum_prod_type]

theorem weight_scale (X : Matrix D J ℂ) (c : ℝ) :
    probabilityWeight ((c : ℂ) • X) = c^2 * probabilityWeight X := by
  rw [weight_rows,weight_rows,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [weight,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_sum]

theorem probabilities_sum (P : Oriented k) (X : Matrix (Occ k) J ℂ) :
    ∑ I, probabilities P X I = probabilityWeight X := by
  have he : ∑ I, probabilities P X I = probabilityWeight ((matrixOf P)ᴴ * X) :=
    (weight_rows _).symm
  rw [he,probabilityWeight,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,unitOf,Matrix.one_mul,
    probabilityWeight]

def scaleBy (X : Matrix D J ℂ) := (Real.sqrt (probabilityWeight X))⁻¹

def normalize (X : Matrix D J ℂ) := (scaleBy X : ℂ) • X

theorem scale_sq (X : Matrix D J ℂ) : scaleBy X ^ 2 = (probabilityWeight X)⁻¹ := by
  rw [scaleBy,inv_pow,Real.sq_sqrt (Monitoring.weight_nn X)]

theorem normalize_one {X : Matrix D J ℂ} (hx : 0 < probabilityWeight X) :
    probabilityWeight (normalize X) = 1 := by
  rw [normalize,weight_scale,scale_sq,inv_mul_cancel₀ hx.ne']

theorem block_normalize (X : Matrix (Occ (m+n)) J ℂ) :
    block m n (normalize X) = normalize (block m n X) := by
  ext i j
  simp only [block,normalize,Matrix.smul_apply,of_apply]
  change (scaleBy X : ℂ) • _ = (scaleBy (block m n X) : ℂ) • _
  rw [scaleBy,scaleBy,block_weight]

theorem normalized_renyi (hu : b ≤ 1/2) (X : Matrix (Occ m) J ℂ) :
    spectralRenyi b (values (normalize X)) = trajectoryEntropy b X := by
  have h : normalize X * (normalize X)ᴴ =
      (((probabilityWeight X)⁻¹ : ℝ) : ℂ) • (X * Xᴴ) := by
    rw [normalize,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← pow_two,← Complex.ofReal_pow,scale_sq]
  rw [entropy_eq hu,power_aux b (inv_nonneg.mpr (Monitoring.weight_nn X)) h,power_eq,
    trajectoryEntropy,spectralRenyi,if_neg (by linarith : b ≠ 1),mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [div_eq_inv_mul,Real.mul_rpow (inv_nonneg.mpr (Monitoring.weight_nn X))
    (coefficients_nn X i)]
  rfl

end Monitoring.Clip
