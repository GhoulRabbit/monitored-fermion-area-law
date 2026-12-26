import BondIncrement

/-! White noise with an even diagonal part D and an endpoint-odd part
A, driven by the same Brownian motion. The commutator in the drift is
absorbed with the uniform loss R² ↦ R²+1/4. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset
open scoped ComplexConjugate
variable {V : Type*} [Fintype V]

theorem mass_add_complex (x y : V → ℂ) (z : ℂ) :
    squareMass (x + z • y) =
      squareMass x + 2*(z*(star x ⬝ᵥ y)).re + Complex.normSq z * squareMass y := by
  have he := congrArg Complex.re (star_self_mass (x + z • y))
  rw [Complex.ofReal_re] at he
  rw [← he,star_add,star_smul,Complex.star_def,
    add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,star_self_mass,star_self_mass,
    star_dotProduct y x,Complex.star_def]
  simp only [smul_eq_mul,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

def mixedDrift (D A : Operator V) (z : ℂ) (x : V → ℂ) :=
  driftPair x ((-(1:ℂ)/2) • ((D + z • A) *ᵥ ((D + z • A) *ᵥ x))) +
    squareMass ((-Complex.I) • ((D + z • A) *ᵥ x))

theorem common_noise {D A : Operator V} (hd : Dᴴ = D) (ha : Aᴴ = A)
    (z : ℂ) (x : V → ℂ) :
    mixedDrift D A z x =
      2*z.im^2*squareMass (A *ᵥ x) - 2*z.im*(star (D *ᵥ x) ⬝ᵥ (A *ᵥ x)).im := by
  have adj (H : Operator V) (y : V → ℂ) :
      star x ⬝ᵥ (H *ᵥ y) = star (Hᴴ *ᵥ x) ⬝ᵥ y := by
    rw [star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]
  rw [mixedDrift,driftPair,dotProduct_smul,mass_scalar,Complex.normSq_neg,
    Complex.normSq_I,one_mul,adj]
  simp only [conjTranspose_add,conjTranspose_smul,hd,ha,Matrix.add_mulVec,Matrix.smul_mulVec_assoc]
  rw [mass_add_complex,star_add,star_smul,star_star,
    add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,star_self_mass,star_self_mass,
    star_dotProduct (A *ᵥ x) (D *ᵥ x),Complex.star_def]
  simp only [smul_eq_mul,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.one_re,Complex.one_im,
    Complex.neg_re,Complex.neg_im]
  ring

theorem joint_norm {D A : Operator V} {b : ℝ}
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (x : V → ℂ) :
    squareMass (D *ᵥ x) + squareMass (A *ᵥ x) ≤ b^2*squareMass x := by
  have hp' := hp.2 x
  have hm' := hm.2 x
  rw [Matrix.add_mulVec] at hp'
  rw [Matrix.sub_mulVec] at hm'
  have h := mass_add_real (D *ᵥ x) (A *ᵥ x) 1
  have h' := mass_add_real (D *ᵥ x) (A *ᵥ x) (-1)
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_smul,neg_smul,← sub_eq_add_neg] at h h'
  linarith

theorem mixed_cap {D A : Operator V} {b R : ℝ} {z : ℂ}
    (hd : Dᴴ = D) (ha : Aᴴ = A) (hp : normCap (D+A) b) (hm : normCap (D-A) b)
    (hz : ‖z‖ ≤ R) (x : V → ℂ) :
    mixedDrift D A z x ≤ (2*(R^2+1/4)*b^2)*squareMass x := by
  have hs := mass_zero_le ((A *ᵥ x) + (2*Complex.I*(z.im:ℂ)) • (D *ᵥ x))
  rw [mass_add_complex,star_dotProduct (A *ᵥ x) (D *ᵥ x),Complex.star_def] at hs
  simp only [Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,
    Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] at hs
  have ht : z.im^2 ≤ R^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans hz) 2
  rw [common_noise hd ha]
  refine le_trans ?_ (show 2*(R^2+1/4)*(squareMass (D *ᵥ x)+squareMass (A *ᵥ x))
    ≤ (2*(R^2+1/4)*b^2)*squareMass x from
      (mul_le_mul_of_nonneg_left (joint_norm hp hm x) (by positivity : 0 ≤ 2*(R^2+1/4))).trans_eq
        (by ring))
  linarith [mul_le_mul_of_nonneg_right ht (mass_zero_le (A *ᵥ x)),
    mul_le_mul_of_nonneg_right ht (mass_zero_le (D *ᵥ x)),mass_zero_le (D *ᵥ x)]

end Monitoring.Bond