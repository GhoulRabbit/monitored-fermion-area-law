import Monitoring.ClipGram

/-! Multiplication on either side, with no invertibility hypothesis at
vanishing weights. The right factor may enlarge the column index. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J K : Type*} [Fintype D] [Fintype J] [Fintype K] [DecidableEq D]
  {p b : ℝ}

theorem normalized_left {A : Matrix D D ℂ} (hp : 0 ≤ p)
    (h : A * Aᴴ = (p : ℂ) • (1 : Matrix D D ℂ)) :
    ∃ W : Matrix D D ℂ, W * Wᴴ = 1 ∧ A = (Real.sqrt p : ℂ) • W := by
  have sq : (Real.sqrt p : ℂ)^2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp]
  rcases hp.eq_or_lt with he|he
  · subst p
    have ha : A = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp (by simpa using h)
    exact ⟨1,by simp,by simp [ha]⟩
  have nz : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr he).ne'
  refine ⟨(Real.sqrt p : ℂ)⁻¹ • A,?_,(smul_inv_smul₀ nz A).symm⟩
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,h]
  have hs : star ((Real.sqrt p : ℂ)⁻¹) = (Real.sqrt p : ℂ)⁻¹ := by simp
  rw [hs,smul_smul,smul_smul,← pow_two,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 nz),
      one_smul]

theorem power_left (b : ℝ) (M : Matrix D J ℂ) {A : Matrix D D ℂ}
    (hp : 0 ≤ p) (h : A * Aᴴ = (p : ℂ) • (1 : Matrix D D ℂ)) :
    schmidtPower (2*b) (A * M) = p^b * schmidtPower (2*b) M := by
  obtain ⟨W,hw,ha⟩ := normalized_left hp h
  apply power_gram b hp (Matrix.mul_eq_one_comm.mp hw) hw
  have sq : (Real.sqrt p : ℂ)^2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp]
  rw [ha,Matrix.smul_mul,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Complex.star_def,Complex.conj_ofReal,← pow_two,sq,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem power_aux (b : ℝ) {M : Matrix D J ℂ} {N : Matrix D K ℂ} (hp : 0 ≤ p)
    (h : N * Nᴴ = (p : ℂ) • (M * Mᴴ)) :
    schmidtPower (2*b) N = p^b * schmidtPower (2*b) M :=
  power_gram b (W := 1) hp (by simp) (by simp) (by simpa using h)

theorem power_right [DecidableEq J] (b : ℝ) (M : Matrix D J ℂ) {B : Matrix J K ℂ}
    (hp : 0 ≤ p) (h : B * Bᴴ = (p : ℂ) • (1 : Matrix J J ℂ)) :
    schmidtPower (2*b) (M * B) = p^b * schmidtPower (2*b) M := by
  apply power_aux b hp
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B Bᴴ,h,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul]

end Monitoring.Clip
