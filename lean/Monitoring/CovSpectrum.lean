import Monitoring.CovAxes

/-! Each real plane gives two orthogonal complex eigenvectors with
complementary eigenvalues. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Module
open scoped ComplexOrder
variable {k m n : ℕ}

def axis (X : Axes k) (i : Mode k) : CVec k := fun j => (X i j : ℂ)

theorem axis_dot {X : Axes k} (hX : orthAxes X) (i j : Mode k) :
    axis X i ⬝ᵥ axis X j = if j = i then 1 else 0 := by
  simp [axis,dotProduct,← Complex.ofReal_mul,← Complex.ofReal_sum,hX i j,apply_ite Complex.ofReal]

theorem axis_star (X : Axes k) (i : Mode k) : star (axis X i) = axis X i := by
  funext j
  simp [axis]

def spin (X : Axes k) (i : Mode k) :=
  if i.2 then star (pairVector X i.1) else pairVector X i.1

theorem spin_dot {X : Axes k} (hX : orthAxes X) (i j : Mode k) :
    star (spin X i) ⬝ᵥ spin X j = if i = j then 2 else 0 := by
  have ep (i : Fin k) : pairVector X i = axis X (i,false) - Complex.I • axis X (i,true) := rfl
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  cases b <;> cases c <;> by_cases hh : i = j <;>
    simp [spin,ep,star_smul,star_sub,axis_star,Complex.star_def,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,axis_dot hX,hh,eq_comm,← sq,Complex.I_sq] <;>
    norm_num [hh,eq_comm]

def basis (X : Axes k) : Coeff k :=
  Matrix.of fun a j => spin X j a / (Real.sqrt 2:ℂ)

theorem basis_unit {X : Axes k} (hX : orthAxes X) :
    (basis X)ᴴ * basis X = 1 := by
  have h : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ) = 2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat]
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,basis,Matrix.of_apply,Complex.star_def,
    map_div₀,Complex.conj_ofReal,div_mul_div_comm,← sum_div,h,one_apply]
  change (star (spin X i) ⬝ᵥ spin X j) / 2 = _
  rw [spin_dot hX]
  split <;> norm_num

def parts (q : Fin k → ℝ) (i : Mode k) := if i.2 then 1 - q i.1 else q i.1

theorem pair_diagonal {H : Coeff k} (hh : H.IsHermitian)
    (ht : Hᵀ = 1-H) {X : Axes k} {q : Fin k → ℝ}
    (he : ∀ i, H *ᵥ pairVector X i = (q i:ℂ) • pairVector X i) :
    H * basis X = basis X * realDiag (parts q) := by
  have h (i : Mode k) : H *ᵥ spin X i = (parts q i : ℂ) • spin X i := by
    rcases i with ⟨i,b⟩
    cases b
    · exact he i
    have h := congrArg star (he i)
    rw [star_mulVec,hh.eq,← mulVec_transpose,ht,sub_mulVec,one_mulVec,star_smul,
      Complex.star_def,Complex.conj_ofReal] at h
    change H *ᵥ star (pairVector X i) = ((1-q i:ℝ):ℂ) • star (pairVector X i)
    rw [← sub_sub_cancel (star (pairVector X i)) (H *ᵥ star (pairVector X i)),h,
      Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  ext i j
  rw [realDiag,mul_diagonal]
  simp only [basis,mul_apply,of_apply,← mul_div_assoc,← sum_div]
  change (H *ᵥ spin X j) i / _ = _
  rw [h,Pi.smul_apply,smul_eq_mul]
  ring

theorem plane_entropy {H : Coeff k} (hh : H.IsHermitian)
    (ht : Hᵀ = 1-H) {X : Axes k} {q : Fin k → ℝ} (ho : orthAxes X)
    (he : ∀ i, H *ᵥ pairVector X i = (q i:ℂ) • pairVector X i) (b : ℝ) :
    entropy b hh.eigenvalues = ∑ i, binary b (q i) := by
  let U : Coeff k := hh.eigenvectorUnitary
  have hV := basis_unit ho
  have hV' := Matrix.mul_eq_one_comm.mp hV
  have de : U * realDiag hh.eigenvalues * Uᴴ = basis X * realDiag (parts q) * (basis X)ᴴ := by
    rw [← pair_diagonal hh ht he,Matrix.mul_assoc H,hV',Matrix.mul_one]
    exact hh.spectral_theorem.symm
  have h := diag_unique (U:=U) (unitary.coe_star_mul_self _) hV (unitary.coe_mul_star_self _)
    hV' de (binary b)
  have symm (x : ℝ) : binary b (1-x) = binary b x := by
    unfold binary
    rw [sub_sub_cancel]
    split <;> rw [add_comm]
  rw [entropy,h]
  simp only [Mode,Fintype.sum_prod_type,Fintype.sum_bool,parts,ite_true,Bool.false_eq_true,
    ite_false,symm,sum_add_distrib]
  ring

end Monitoring.Covariance
