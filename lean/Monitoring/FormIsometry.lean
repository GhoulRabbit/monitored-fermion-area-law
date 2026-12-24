import Monitoring.FormCarry

/-! Normalizing an intertwiner by its vacuum weight. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ} {W : Mode k → Mat k}

def creation (W : Mode k → Mat k) (i : Fin k) : Mat k :=
  (2 : ℂ)⁻¹ • (W (i,false) - Complex.I • W (i,true))

theorem creation_eq (i : Fin k) : creation chainMajorana i = createSite i := by
  rw [creation,← createSite_mode,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem carries_creation {M : Mat k} (hM : ∀ j, carries W M j) (i : Fin k) :
    M * createSite i = creation W i * M := by
  rw [← creation_eq,creation,creation,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,hM _,hM _]

theorem carry_gram {M : Mat k} (hs : ∀ i, (W i)ᴴ = W i) (hM : ∀ j, carries W M j) :
    Mᴴ * M = ((scale (rowsOf M) : ℂ)^2) • (1 : Mat k) := by
  have hc (i : Mode k) : carries chainMajorana (Mᴴ * M) i := by
    have h := congrArg Matrix.conjTranspose (hM i)
    simp only [conjTranspose_mul,chain_star,hs] at h
    unfold carries
    rw [mul_assoc,hM i,← mul_assoc,← h,mul_assoc]
  have h := gram_scale (V := (1 : Mat k)) (A := M) (by simp) (fun _ => 1)
    (by simp) (by intro i; simpa only [mul_one,one_smul,creation_eq] using carries_creation hc i)
  simpa [weight] using h

theorem implement_modes (hw : majoranaRelations W) (hs : ∀ i, (W i)ᴴ = W i)
    (hm : ∀ i, W i ∈ modes k) :
    ∃ V : Mat k, V * Vᴴ = 1 ∧ moves V ∧ ∀ i, V * createSite i * Vᴴ = creation W i := by
  obtain ⟨M,hn,hM⟩ := exists_carry hw
  have hd : (scale (rowsOf M) : ℂ) ≠ 0 := by
    apply scale_ne
    intro h
    apply hn
    ext i j
    exact congrFun (congrFun h i) j
  let V := (scale (rowsOf M) : ℂ)⁻¹ • M
  have hV (i : Mode k) : carries W V i := by
    unfold V carries
    rw [smul_mul_assoc,hM i,mul_smul_comm]
  have hl : V * Vᴴ = 1 := by
    apply Matrix.mul_eq_one_comm.mp
    unfold V
    rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,carry_gram hs hM]
    have hstar : star ((scale (rowsOf M) : ℂ)⁻¹) = (scale (rowsOf M) : ℂ)⁻¹ := by simp
    rw [hstar,smul_smul,smul_smul,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hd),one_smul]
  refine ⟨V,hl,moves_of_generators (fun i => ⟨_,hm i,hV i⟩),?_⟩
  intro i
  rw [carries_creation hV,mul_assoc,hl,mul_one]

theorem admits_of_modes {A : Mat k} (ha : regular A)
    (hw : majoranaRelations W) (hs : ∀ i, (W i)ᴴ = W i) (hm : ∀ i, W i ∈ modes k)
    (r : Box k) (hr : ∀ i, (r i).val ≠ 0)
    (he : ∀ i, (Aᴴ * A) * creation W i =
      ((r i).val : ℂ)^2 • (creation W i * (Aᴴ * A))) :
    rowsOf A ∈ admits chainMajorana := by
  obtain ⟨V,hu,hv,eq⟩ := implement_modes hw hs hm
  apply admits_from_eigen ha hu hv r hr
  intro i
  rw [eq]
  exact he i

end Monitoring.Frame
