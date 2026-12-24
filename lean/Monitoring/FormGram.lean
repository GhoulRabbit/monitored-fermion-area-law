import Monitoring.FormMetric

/-! Recovering the scale and occupation ratios from creation eigenoperators. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

theorem empty_gram (M : Mat k) : ∃ d : ℝ, 0 ≤ d ∧ (Mᴴ * M) ∅ ∅ = (d : ℂ) := by
  refine ⟨∑ i, ‖M i ∅‖ ^ 2,by positivity,?_⟩
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply,Complex.ofReal_pow]
  exact Complex.conj_mul' _

theorem gram_scale {A V : Mat k} (hu : V * Vᴴ = 1) (z : Fin k → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (he : ∀ i, ((A * V)ᴴ * (A * V)) * createSite i =
      z i • (createSite i * ((A * V)ᴴ * (A * V)))) :
    (A * V)ᴴ * (A * V) = ((scale (rowsOf A) : ℂ)^2) • weight z := by
  let M := A * V
  obtain ⟨d,hd,ed⟩ := empty_gram M
  have h : Mᴴ * M = (d : ℂ) • weight z :=
    (gram_of_creation (H := Mᴴ * M) (by rw [conjTranspose_mul,conjTranspose_conjTranspose]) z he).trans
      (by rw [ed])
  have n : scale (rowsOf (Mᴴ * M)) = d := by
    rw [h]
    change ‖hilbert ((d : ℂ) • rowsOf (weight z))‖ = d
    rw [map_smul]
    have hsm := norm_smul (d : ℂ) (hilbert (rowsOf (weight z)))
    rw [Complex.norm_of_nonneg hd] at hsm
    refine hsm.trans ?_
    change d * scale (rowsOf (weight z)) = d
    rw [scale_weight hz,mul_one]
  rw [scale_gram,show scale (rowsOf M) = scale (rowsOf A) from scale_right hu A] at n
  have nd : (scale (rowsOf A) : ℂ)^2 = (d : ℂ) := by
    rw [sq,← Complex.ofReal_mul,n]
  rw [nd]
  exact h

theorem gram_occ (s : ℝ) (r : Box k) :
    ((s : ℂ) • occDiag r)ᴴ * ((s : ℂ) • occDiag r) =
      ((s : ℂ)^2) • weight (fun i => ((r i).val : ℂ)^2) := by
  rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  have hh : (occDiag r)ᴴ = occDiag r := by
    rw [occDiag,diagonal_conjTranspose]
    apply congrArg (diagonal (n := Occ k) (α := ℂ))
    funext a
    rw [Pi.star_apply,← Complex.ofReal_prod]
    exact Complex.conj_ofReal _
  rw [hh,occDiag,diagonal_mul_diagonal,weight]
  simp [sq,Finset.prod_mul_distrib]

theorem admits_from_creation {A V : Mat k} (ha : regular A)
    (hu : V * Vᴴ = 1) (hv : moves V) (r : Box k) (hr : ∀ i, (r i).val ≠ 0)
    (he : ∀ i, ((A * V)ᴴ * (A * V)) * createSite i =
      ((r i).val : ℂ)^2 • (createSite i * ((A * V)ᴴ * (A * V)))) :
    rowsOf A ∈ admits chainMajorana := by
  apply admits_of_right_frame ha hu hv r hr
  rw [gram_occ]
  apply gram_scale hu _ _ he
  intro i
  rw [norm_pow,Complex.norm_of_nonneg (r i).property.1]
  exact pow_le_one₀ (r i).property.1 (r i).property.2

theorem admits_from_eigen {A V : Mat k} (ha : regular A)
    (hu : V * Vᴴ = 1) (hv : moves V) (r : Box k) (hr : ∀ i, (r i).val ≠ 0)
    (he : ∀ i, (Aᴴ * A) * (V * createSite i * Vᴴ) =
      ((r i).val : ℂ)^2 • ((V * createSite i * Vᴴ) * (Aᴴ * A))) :
    rowsOf A ∈ admits chainMajorana := by
  apply admits_from_creation ha hu hv r hr
  intro i
  have h := congrArg (fun X : Mat k => Vᴴ * X * V) (he i)
  have hu' : Vᴴ * V = 1 := Matrix.mul_eq_one_comm.mp hu
  have cancel (X : Mat k) : Vᴴ * (V * X) = X := by rw [← mul_assoc,hu',one_mul]
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc,hu',mul_one,cancel] at h
  simpa only [conjTranspose_mul,mul_assoc] using h

end Monitoring.Frame
