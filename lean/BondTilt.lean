import VectorRecord

/-! The square-mass drift of a single tilted deterministic and noisy bond.
The parameter multiplying the martingale occurs squared, without
conjugation, in the correction to the drift. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset
open scoped ComplexConjugate
variable {D : Type*} [Fintype D]

theorem mass_zero_le (x : D → ℂ) : 0 ≤ squareMass x :=
  sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem star_self_mass (x : D → ℂ) :
    star x ⬝ᵥ x = (squareMass x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    squareMass, Complex.ofReal_sum]

theorem mass_scalar (c : ℂ) (x : D → ℂ) :
    squareMass (c • x) = Complex.normSq c * squareMass x := by
  simp only [squareMass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_sum]

theorem swap_self {A : Matrix D D ℂ} (ha : Aᴴ = A) (x y : D → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := by
  rw [star_mulVec,ha,dotProduct_mulVec]

theorem hermitian_real {A : Matrix D D ℂ} (ha : Aᴴ = A) (x : D → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← Complex.star_def, ← star_dotProduct, swap_self ha]

def driftPair (x y : D → ℂ) := 2 * (star x ⬝ᵥ y).re

theorem drift_add (x y z : D → ℂ) :
    driftPair x (y + z) = driftPair x y + driftPair x z := by
  rw [driftPair, dotProduct_add, Complex.add_re, mul_add]
  rfl

theorem deterministic {A : Matrix D D ℂ} (ha : Aᴴ = A) (z : ℂ) (x : D → ℂ) :
    driftPair x ((-Complex.I * z) • (A *ᵥ x)) =
       2 * z.im * (star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [driftPair, dotProduct_smul, smul_eq_mul, Complex.mul_re, hermitian_real ha]
  simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,
    Complex.neg_im,Complex.I_im]
  ring

theorem correction {B : Matrix D D ℂ} (hb : Bᴴ = B) (z : ℂ) (x : D → ℂ) :
    driftPair x ((-(z^2)/2) • (B *ᵥ (B *ᵥ x))) =
       -(z^2).re * squareMass (B *ᵥ x) := by
  rw [driftPair, dotProduct_smul, smul_eq_mul, ← swap_self hb, star_self_mass,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem noisy {B : Matrix D D ℂ} (hb : Bᴴ = B) (z : ℂ) (x : D → ℂ) :
    driftPair x ((-(z^2)/2) • (B *ᵥ (B *ᵥ x))) +
      squareMass ((-Complex.I * z) • (B *ᵥ x)) =
      2 * z.im^2 * squareMass (B *ᵥ x) := by
  rw [correction hb, mass_scalar, Complex.normSq_mul, Complex.normSq_neg,
    Complex.normSq_I, Complex.normSq_apply]
  simp only [pow_two,Complex.mul_re]
  ring

theorem observation {Q : Matrix D D ℂ} (hq : Qᴴ = Q) (w : ℂ) (x : D → ℂ) :
    driftPair x ((-(Complex.normSq w : ℂ)/2) • (Q *ᵥ (Q *ᵥ x))) +
      squareMass (w • (Q *ᵥ x)) = 0 := by
  rw [driftPair, dotProduct_smul, smul_eq_mul, ← swap_self hq, star_self_mass,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mass_scalar]
  simp only [Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end Monitoring.Bond