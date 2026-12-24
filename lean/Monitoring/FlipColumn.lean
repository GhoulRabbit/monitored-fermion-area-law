import Monitoring.FlipAverage
import Monitoring.RecordParity

/-! The trace norm of a matrix supported on one column. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped Kronecker ComplexOrder
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] {k : ℕ}

theorem schmidt_positive {R : Matrix D D ℂ} (hr : R.PosSemidef) :
    schmidtSum R = R.trace.re := by
  have e : R = leftRoot R := by
    apply hr.eq_sqrt_of_sq_eq (posSemidef_self_mul_conjTranspose R)
    rw [pow_two,hr.isHermitian.eq]
  exact congrArg (fun A : Matrix D D ℂ => A.trace.re) e.symm

def col (a : B) (v : B → ℂ) : Matrix B B ℂ :=
  Matrix.of fun i j => if j = a then v i else 0

def pin (a : B) : Matrix B B ℂ := diagonal fun i => if i = a then 1 else 0

omit [Fintype B] in
theorem pin_star (a : B) : (pin a)ᴴ = pin a := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases e : i = a <;> simp [pin,e]
  · simp [pin,diagonal_apply,h,Ne.symm h]

theorem pin_mul (a : B) : pin a * pin a = pin a := by
  rw [pin,diagonal_mul_diagonal]
  apply congrArg (fun w : B → ℂ => diagonal w)
  funext i
  by_cases h : i = a <;> simp [h]

theorem pin_cost (a : B) : schmidtSum (pin a) = 1 := by
  have h := posSemidef_self_mul_conjTranspose (pin a)
  rw [pin_star,pin_mul] at h
  rw [schmidt_positive h,pin,Matrix.trace_diagonal]
  simp

theorem col_gram (a : B) (v : B → ℂ) :
    (col a v)ᴴ * col a v = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) • pin a := by
  ext i j
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j
      simp only [Matrix.mul_apply,col,conjTranspose_apply,of_apply,if_true,Complex.star_def,
        Complex.conj_mul',smul_apply,pin,diagonal_apply_eq,smul_eq_mul,mul_one,
        Complex.ofReal_sum,Complex.ofReal_pow]
    · simp [col,pin,Matrix.mul_apply,hj,Ne.symm hj]
  · by_cases hij : i = j
    · subst j
      simp [col,pin,Matrix.mul_apply,hi]
    · simp [col,pin,Matrix.mul_apply,hi,hij]

theorem col_cost (a : B) (v : B → ℂ) :
    schmidtSum (col a v) = radius (fun i => ‖v i‖) := by
  let t := radius (fun i => ‖v i‖)
  have h : (col a v)ᴴ * col a v = ((t:ℂ) • pin a)ᴴ * ((t:ℂ) • pin a) := by
    rw [col_gram,conjTranspose_smul,pin_star,Matrix.smul_mul,Matrix.mul_smul,pin_mul,
      smul_smul,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,
      show t^2 = ∑ i, ‖v i‖^2 from radius_sq (fun i => ‖v i‖)]
  rw [schmidt_column_gram h,schmidt_smul_nn t (radius_nonneg _),pin_cost,mul_one]

end Monitoring.Sector
