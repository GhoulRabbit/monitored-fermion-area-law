import RefineCoordinates
import BondMoment

/-! # Scalar tests for complete and weakly centered spectral gates -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {U : Mat k} {z : Ω → Occ k → ℂ}

theorem rotate_entry (U : Mat k) (d : Occ k → ℂ) (i j : Occ k) :
    Bond.rotate U d i j = ∑ a, U i a * d a * star (U j a) := by
  simp only [Bond.rotate,Matrix.mul_apply,Matrix.diagonal_apply,conjTranspose_apply]
  simp

theorem rotate_mul (hu : Uᴴ * U = 1) (d b : Occ k → ℂ) :
    Bond.rotate U d * Bond.rotate U b = Bond.rotate U (fun i => d i * b i) := by
  unfold Bond.rotate
  rw [← diagonal_mul_diagonal,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem rotate_sq (hu : Uᴴ * U = 1) (d : Occ k → ℂ) :
    (Bond.rotate U d)ᴴ * Bond.rotate U d =
      Bond.rotate U (fun i => (Complex.normSq (d i) : ℂ)) := by
  have he : (Bond.rotate U d)ᴴ = Bond.rotate U (fun i => star (d i)) := by
    simp only [Bond.rotate,conjTranspose_mul,conjTranspose_conjTranspose,diagonal_conjTranspose,
      Matrix.mul_assoc]
    rfl
  rw [he,rotate_mul hu]
  apply congrArg (Bond.rotate U)
  funext i
  rw [Complex.normSq_eq_norm_sq,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

theorem rotate_integral (U : Mat k) (hz : ∀ a, Integrable (fun ω => z ω a) ξ)
    (i j : Occ k) : Integrable (fun ω => Bond.rotate U (z ω) i j) ξ ∧
      (∫ ω, Bond.rotate U (z ω) i j ∂ξ) = Bond.rotate U (fun a => ∫ ω, z ω a ∂ξ) i j := by
  have hi (a : Occ k) (_ : a ∈ univ) := ((hz a).const_mul (U i a)).mul_const (star (U j a))
  simp_rw [rotate_entry]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_mul_const,integral_const_mul]

theorem rotate_complete (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (hm : ∀ a, Measurable (fun ω => z ω a))
    (hz : ∀ a, Integrable (fun ω => Complex.normSq (z ω a)) ξ ∧
      (∫ ω, Complex.normSq (z ω a) ∂ξ) = 1) :
    Sector.complete ξ (fun ω => Bond.rotate U (z ω)) := by
  refine ⟨(rotate_bound hu hv hm (fun a => ⟨(hz a).1,(hz a).2.le⟩)).1,fun i j => ?_⟩
  have hi := rotate_integral (z:=fun ω a => (Complex.normSq (z ω a):ℂ)) U
    (fun a => (hz a).1.ofReal) i j
  simp_rw [rotate_sq hu]
  refine ⟨hi.1,hi.2.trans ?_⟩
  have he (a : Occ k) : (∫ ω, (Complex.normSq (z ω a):ℂ) ∂ξ) = 1 := by
    rw [integral_complex_ofReal,(hz a).2,Complex.ofReal_one]
  simp_rw [he]
  rw [Bond.rotate,diagonal_one,Matrix.mul_one,hv]

theorem row_norm (hv : U * Uᴴ = 1) (i : Occ k) : ∑ a, ‖U i a‖ ^ 2 = 1 := by
  have he := congrArg (fun A : Mat k => (A i i).re) hv
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,one_apply_eq,Complex.one_re] using he

theorem row_products (hv : U * Uᴴ = 1) (i j : Occ k) :
    ∑ a, ‖U i a‖ * ‖U j a‖ ≤ 1 := by
  calc
    _ ≤ ∑ a, (‖U i a‖^2 + ‖U j a‖^2)/2 := sum_le_sum (fun a _ => by
      nlinarith only [sq_nonneg (‖U i a‖ - ‖U j a‖)])
    _ = 1 := by rw [← Finset.sum_div,sum_add_distrib,row_norm hv,row_norm hv]; norm_num

theorem rotate_bound_mean (hv : U * Uᴴ = 1) {d : Occ k → ℂ} (hd : ∀ a, ‖d a - 1‖ ≤ e)
    (i j : Occ k) : ‖Bond.rotate U d i j - (1 : Mat k) i j‖ ≤ e := by
  have he : Bond.rotate U (fun _ => 1) = 1 := by rw [Bond.rotate,diagonal_one,Matrix.mul_one,hv]
  rw [← he,rotate_entry,rotate_entry,← sum_sub_distrib]
  calc
    _ ≤ ∑ a, ‖U i a‖ * ‖U j a‖ * e := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_star,mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hd a) (by positivity)
    _ ≤ e := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left ((norm_nonneg _).trans (hd i)) (row_products hv i j)

end Monitoring.Refine
