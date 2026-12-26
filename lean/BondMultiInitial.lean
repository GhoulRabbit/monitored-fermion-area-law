import BondMultiContinuum

/-! A uniform terminal entropy estimate for all unit inputs also holds
after any independent complete initial instrument. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset Frame Clip Sector Covariance Approximation MeasureTheory Filter
open scoped Classical
variable {k m n : ℕ} {Ω Λ R : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype R]
    {ξ : Measure Ω} {η : Measure Λ} {K : Ω → Mat (m+n)} {A : Λ → Mat (m+n)}
    {b L : ℝ} {Y : Matrix (Occ (m+n)) R ℂ}

theorem zero_weight_zero {Z : Matrix (Occ k) R ℂ} (hz : probabilityWeight Z = 0) :
    Z = 0 := by
  rw [weight_rows] at hz
  have h := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun i => Clip.weight (fun j => Z i j))
    (fun i _ => sum_nonneg fun _ _ => sq_nonneg _)).mp hz
  ext i j
  have h1 := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun u => ‖Z i u‖ ^ 2) (fun _ _ => sq_nonneg _)).mp (h i (mem_univ _))
  simpa using h1 j (mem_univ _)

theorem normalize_scaled {c : ℝ} (hc : 0 < c) (Z : Matrix (Occ k) R ℂ) :
    Clip.normalize ((c:ℂ) • Z) = Clip.normalize Z := by
  simp only [Clip.normalize,Clip.scaleBy,weight_scale,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le,smul_smul,← Complex.ofReal_mul]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne',mul_one]

theorem observed_scale {c : ℝ} (hc : 0 < c) (hb : b ≤ 1/2) (M : Mat (m+n))
    (Y : Matrix (Occ (m+n)) R ℂ) :
    observed m n b M ((c:ℂ) • Y) = observed m n b M Y := by
  rw [observed,observed,Matrix.mul_smul,← normalized_renyi hb,← normalized_renyi hb,
    ← block_normalize,← block_normalize,normalize_scaled hc]

def entropyMass (b : ℝ) (M : Mat (m+n)) (Y : Matrix (Occ (m+n)) R ℂ) :=
  probabilityWeight (M * Y) * observed m n b M Y

theorem entropyMass_scale {c : ℝ} (hc : 0 < c) (hb : b ≤ 1/2) (M : Mat (m+n))
    (Y : Matrix (Occ (m+n)) R ℂ) :
    entropyMass (m:=m) (n:=n) b M ((c:ℂ) • Y) = c^2 * entropyMass (m:=m) (n:=n) b M Y := by
  rw [entropyMass,entropyMass,observed_scale hc hb,Matrix.mul_smul,weight_scale,mul_assoc]

theorem unnormalized_estimate (hk : Sector.complete ξ K) (hb : 0 < b) (hu : b ≤ 1/2)
    (h : ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
      (∫ ω, observed m n b (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤ L)
    (Y : Matrix (Occ (m+n)) R ℂ) :
    (∫ ω, entropyMass (m:=m) (n:=n) b (K ω) Y ∂ξ) ≤ probabilityWeight Y * L := by
  rcases (Monitoring.weight_nn Y).eq_or_lt with hy|hy
  · have he := zero_weight_zero hy.symm
    rw [← hy,he]
    simp [entropyMass,probabilityWeight]
  let Z := Clip.normalize Y
  have hz : probabilityWeight Z = 1 := normalize_one hy
  haveI := hk.probability hz
  have ha : Integrable (fun ω => observed m n b (K ω) Z) (bornMeasure ξ (fun ω => K ω * Z)) := by
    apply entropy_integrable hb hu
    intro i j
    exact (hk.1.product (constant_entries Z)) (merge m n (i,j.1)) j.2
  have ha' : (∫ ω, entropyMass (m:=m) (n:=n) b (K ω) Z ∂ξ) ≤ L :=
    ((born_equiv (hk.1.product (constant_entries Z)) _ _).mp ⟨ha,h Z hz⟩).2
  have hc : 0 < Clip.scaleBy Y := inv_pos.mpr (Real.sqrt_pos.mpr hy)
  simp only [Z,Clip.normalize,entropyMass_scale hc hu,scale_sq,integral_const_mul] at ha'
  exact (inv_mul_le_iff₀ hy).mp ha'

end Monitoring.Bond
