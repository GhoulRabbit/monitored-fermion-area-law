import Monitoring.ClipProject

/-! Diagonal functions of the positive square root of M M†. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D]

def singular (M : Matrix D J ℂ) (i : D) :=
  Real.sqrt ((posSemidef_self_mul_conjTranspose M).1.eigenvalues i)

def basisOf (M : Matrix D J ℂ) : Matrix D D ℂ :=
  (posSemidef_self_mul_conjTranspose M).1.eigenvectorUnitary

def band (M : Matrix D J ℂ) (x : D → ℝ) : Matrix D D ℂ :=
  basisOf M * diagonal (fun i => (x i : ℂ)) * (basisOf M)ᴴ

theorem singular_nn (M : Matrix D J ℂ) (i : D) : 0 ≤ singular M i :=
  Real.sqrt_nonneg _

theorem band_root (M : Matrix D J ℂ) : band M (singular M) = leftRoot M := rfl

theorem basis_left (M : Matrix D J ℂ) : (basisOf M)ᴴ * basisOf M = 1 :=
  unitary.coe_star_mul_self (posSemidef_self_mul_conjTranspose M).1.eigenvectorUnitary

theorem basis_right (M : Matrix D J ℂ) : basisOf M * (basisOf M)ᴴ = 1 :=
  unitary.coe_mul_star_self (posSemidef_self_mul_conjTranspose M).1.eigenvectorUnitary

theorem band_pos (M : Matrix D J ℂ) {x : D → ℝ} (h : ∀ i, 0 ≤ x i) :
    (band M x).PosSemidef := by
  have hp : (diagonal (fun i => (x i : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨h i,rfl⟩
  exact hp.mul_mul_conjTranspose_same _

theorem band_mono (M : Matrix D J ℂ) {x y : D → ℝ} (h : ∀ i, x i ≤ y i) :
    (band M y - band M x).PosSemidef := by
  unfold band
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  refine posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨?_,?_⟩
  · exact sub_nonneg.mpr (h i)
  · simp

theorem band_const (M : Matrix D J ℂ) (t : ℝ) :
    band M (fun _ => t) = (t : ℂ) • (1 : Matrix D D ℂ) := by
  have e : diagonal (fun _ : D => (t : ℂ)) = (t : ℂ) • (1 : Matrix D D ℂ) := by
    ext i j
    by_cases ij : i = j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,ij]
  unfold band
  rw [e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,basis_right]

theorem band_mul (M : Matrix D J ℂ) (x y : D → ℝ) :
    band M x * band M y = band M (fun i => x i * y i) := by
  unfold band
  rw [conj_diag_mul _ (basis_left M)]
  simp only [Complex.ofReal_mul]

theorem band_trace (M : Matrix D J ℂ) (x : D → ℝ) :
    (band M x).trace.re = ∑ i, x i := by
  unfold band
  rw [trace_mul_cycle,basis_left,Matrix.one_mul,trace_diagonal,← Complex.ofReal_sum]
  rfl

def capped (t : ℝ) (M : Matrix D J ℂ) : ℝ := ∑ i, min (singular M i) t

def high (M : Matrix D J ℂ) (t : ℝ) (i : D) : ℝ := if t < singular M i then 1 else 0

theorem band_high (M : Matrix D J ℂ) (t : ℝ) :
    project (band M (high M t)) := by
  have e : (fun i => high M t i * high M t i) = high M t := by
    funext i
    unfold high
    split <;> simp
  exact ⟨(band_pos M (x := high M t) (by intro i; unfold high; split <;> norm_num)).1.eq,
    by rw [band_mul,e]⟩

theorem band_low (M : Matrix D J ℂ) (t : ℝ) :
    1 - band M (high M t) = band M (fun i => 1 - high M t i) := by
  have e : (1 : Matrix D D ℂ) = band M (fun _ => 1) := by rw [band_const]; simp
  rw [e]
  unfold band
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]

end Monitoring.Clip
