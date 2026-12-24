import Monitoring.CovBalance
import Monitoring.CovSpectrum

/-! From the complementary eigenvalues to the full reduced spectrum.
The orientation chosen in paired_axes keeps each denominator positive. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Sector
variable {k m n : ℕ} {E : Type*} [Fintype E]


def odds (q : ℝ) := (1-q)/q

theorem odds_nn {q : ℝ} (hq : 1/2 ≤ q) (hu : q ≤ 1) : 0 ≤ odds q :=
  div_nonneg (sub_nonneg.mpr hu) (by linarith)

theorem mode_equation (P : Oriented (m+n)) (X : Axes m) (i : Fin m) {q : ℝ}
    (hq : 1/2 ≤ q) (he : part m n P *ᵥ pairVector X i = (q:ℂ) • pairVector X i) :
    reduced m n P * creation (alongAxis X) i =
      (odds q:ℂ) • (creation (alongAxis X) i * reduced m n P) := by
  have hq0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have g := congrArg (fun M : Mat m => (q:ℂ)⁻¹ • M) (balance P he)
  simp only [inv_smul_smul₀ hq0,smul_smul,← div_eq_inv_mul,← Complex.ofReal_div] at g
  rw [creation_axis,Matrix.mul_smul,Matrix.smul_mul,g,smul_comm]
  rfl

theorem transport_eigen {V H A B : Mat k} (hv : V * Vᴴ = 1)
    (e : V * A * Vᴴ = B) {z : ℂ} (h : H * B = z • (B * H)) :
    Vᴴ * H * V * A = z • (A * (Vᴴ * H * V)) := by
  have hv' := Matrix.mul_eq_one_comm.mp hv
  have g := congrArg (fun M : Mat k => Vᴴ * M * V) h
  simp only [← e,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hv',Matrix.mul_one] at g
  rw [← Matrix.mul_assoc Vᴴ V,hv',Matrix.one_mul] at g
  simpa only [Matrix.mul_assoc] using g

def diagonalWeight (c : ℝ) (r : Fin k → ℝ) (J : Occ k) : ℝ := c * (∏ i ∈ J, r i)

theorem weights_of_axes (P : Oriented (m+n)) {X : Axes m} {q : Fin m → ℝ}
    (ho : orthAxes X)
    (he : ∀ i, 1/2 ≤ q i ∧ q i ≤ 1 ∧ part m n P *ᵥ pairVector X i =
        (q i:ℂ) • pairVector X i) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : ℝ → ℝ,
      (∑ j, f (values (state m n P) j)) =
        ∑ J, f (diagonalWeight c (fun i => odds (q i)) J) := by
  obtain ⟨V,hv,_,h⟩ := implement_modes (axes_car ho) (axes_star X) (axes_mem X)
  have hv' := Matrix.mul_eq_one_comm.mp hv
  let H := Vᴴ * reduced m n P * V
  let Y := (state m n P)ᴴ * V
  have hy : Yᴴ * Y = H := by
    simp only [Y,H,reduced,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  let c := ∑ i, ‖Y i ∅‖ ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have ec : (Yᴴ * Y) ∅ ∅ = (c:ℂ) := by
    rw [Matrix.mul_apply,show c = ∑ i, ‖Y i ∅‖ ^ 2 from rfl,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply,Complex.ofReal_pow]
    exact Complex.conj_mul' _
  rw [hy] at ec
  have hs : Hᴴ = H := by rw [← hy,conjTranspose_mul,conjTranspose_conjTranspose]
  have hH := gram_of_creation hs (fun i => (odds (q i):ℂ))
    (fun i => transport_eigen hv (h i) (mode_equation P X i (he i).1 (he i).2.2))
  rw [ec] at hH
  have hd : H = realDiag (diagonalWeight c (fun i => odds (q i))) := by
    rw [hH]
    ext i j
    by_cases e : i = j <;> simp [realDiag,Frame.weight,diagonal_apply,e,diagonalWeight]
  refine ⟨c,hc,fun f => ?_⟩
  apply diag_unique (U:=basisOf (state m n P)) (V:=V) (basis_left _) hv' (basis_right _) hv _ f
  rw [← gram_eq,← hd]
  change reduced m n P = V * (Vᴴ * reduced m n P * V) * Vᴴ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one]

end Monitoring.Covariance
