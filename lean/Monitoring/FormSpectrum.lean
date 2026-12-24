import Monitoring.FormReduction
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Eigenvalues of the positive complex orthogonal action occur in reciprocal pairs. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset Module
open scoped ComplexOrder
variable {k : ℕ}

abbrev CVec (k : ℕ) := Mode k → ℂ
abbrev PlaneSpace (k : ℕ) := Submodule ℂ (CVec k)

def spectralSpace (H : Coeff k) (U : PlaneSpace k) : Prop :=
  (∀ x ∈ U, star x ∈ U) ∧ ∀ x ∈ U, H *ᵥ x ∈ U

theorem gram_orth {R : Coeff k} (h : Rᵀ * R = 1) :
    (Rᴴ * R)ᵀ * (Rᴴ * R) = 1 := by
  have he := congrArg Matrix.conjTranspose (Matrix.mul_eq_one_comm.mp h)
  rw [conjTranspose_mul,conjTranspose_one] at he
  have e : (Rᴴ)ᵀ * Rᴴ = 1 := he
  rw [transpose_mul,mul_assoc,← mul_assoc (Rᴴ)ᵀ,e,one_mul,h]

theorem star_swap {H : Coeff k} (hs : Hᴴ = H) (x y : CVec k) :
    star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  rw [star_mulVec,hs,dotProduct_mulVec]

theorem unit_pairing {H : Coeff k} (ho : Hᵀ * H = 1) (x y : CVec k) :
    (H *ᵥ x) ⬝ᵥ (H *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec,← vecMul_transpose H x,vecMul_vecMul,ho,vecMul_one]

theorem star_reciprocal {H : Coeff k} (hs : Hᴴ = H) (ho : Hᵀ * H = 1)
    {x : CVec k} {a : ℝ} (ha : a ≠ 0) (e : H *ᵥ x = (a : ℂ) • x) :
    H *ᵥ star x = ((a⁻¹ : ℝ) : ℂ) • star x := by
  have h := congrArg star e
  rw [star_mulVec,hs,← mulVec_transpose,star_smul] at h
  have g := congrArg (fun z => H *ᵥ z) h
  simp only [mulVec_mulVec,Matrix.mul_eq_one_comm.mp ho,one_mulVec,mulVec_smul,
    Complex.star_def,Complex.conj_ofReal] at g
  rw [Complex.ofReal_inv]
  exact (inv_smul_eq_iff₀ (by exact_mod_cast ha : (a : ℂ) ≠ 0)).mpr g |>.symm

theorem gram_pos {R : Coeff k} (hr : Rᵀ * R = 1) {x : CVec k} (hx : x ≠ 0) :
    0 < star x ⬝ᵥ ((Rᴴ * R) *ᵥ x) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,dotProduct_star_self_pos_iff]
  intro h
  apply hx
  have ht := congrArg (fun z => Rᵀ *ᵥ z) h
  simpa only [mulVec_mulVec,hr,one_mulVec,mulVec_zero] using ht

theorem positive_eigenvalue {R : Coeff k} (hr : Rᵀ * R = 1)
    {x : CVec k} (hx : x ≠ 0) {c : ℂ} (e : (Rᴴ * R) *ᵥ x = c • x) :
    ∃ a : ℝ, 0 < a ∧ c = (a : ℂ) := by
  have h := gram_pos hr hx
  rw [e,dotProduct_smul,smul_eq_mul] at h
  have hp := Complex.pos_iff.mp h
  have hq := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hx)
  rw [Complex.mul_re,Complex.mul_im,← hq.2,mul_zero,sub_zero,mul_zero,zero_add] at hp
  have hc := (mul_pos_iff_of_pos_right hq.1).mp hp.1
  refine ⟨c.re,hc,?_⟩
  exact Complex.ext rfl ((mul_eq_zero.mp hp.2.symm).resolve_right hq.1.ne')

theorem active_eigen {H : Coeff k} (hs : Hᴴ = H) {U : PlaneSpace k}
    (hi : ∀ x ∈ U, H *ᵥ x ∈ U) {u : CVec k} (hu : u ∈ U) (he : H *ᵥ u ≠ u) :
    ∃ x ∈ U, x ≠ 0 ∧ ∃ c : ℂ, c ≠ 1 ∧ H *ᵥ x = c • x := by
  let f := H.mulVecLin
  let D := U.map (f - LinearMap.id)
  have hf (a : CVec k) : (f - LinearMap.id : Module.End ℂ (CVec k)) a = H *ᵥ a - a := rfl
  have hd : H *ᵥ u - u ∈ D := ⟨u,hu,rfl⟩
  letI : Nontrivial D :=
    ⟨⟨⟨_,hd⟩,0,fun h => sub_ne_zero.mpr he (congrArg Subtype.val h)⟩⟩
  have hin : ∀ y ∈ D, f y ∈ D := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨H *ᵥ v,hi _ hv,?_⟩
    rw [hf,hf]
    exact (map_sub f (f v) v).symm
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (f.restrict hin)
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have ne : v.val ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have eq : H *ᵥ v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  obtain ⟨y,hy,ey⟩ := v.property
  rw [hf] at ey
  refine ⟨v.val,ey ▸ U.sub_mem (hi _ hy) hy,ne,c,?_,eq⟩
  intro ec
  rw [ec,one_smul] at eq
  have p := star_swap hs v.val y
  rw [eq] at p
  apply ne
  apply dotProduct_star_self_eq_zero.mp
  calc
    _ = star v.val ⬝ᵥ (H *ᵥ y - y) := by rw [ey]
    _ = 0 := by rw [dotProduct_sub,← p,sub_self]

theorem contracting_mode {R : Coeff k} (hr : Rᵀ * R = 1) {U : PlaneSpace k}
    (hi : spectralSpace (Rᴴ * R) U) {u : CVec k} (hu : u ∈ U)
    (he : (Rᴴ * R) *ᵥ u ≠ u) :
    ∃ x ∈ U, x ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (Rᴴ * R) *ᵥ x = (a : ℂ) • x := by
  have hs : (Rᴴ * R)ᴴ = Rᴴ * R := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  obtain ⟨x,hx,hn,c,hc,e⟩ := active_eigen hs hi.2 hu he
  obtain ⟨a,ha,rfl⟩ := positive_eigenvalue hr hn e
  rcases lt_trichotomy a 1 with h|h|h
  · exact ⟨x,hx,hn,a,ha,h,e⟩
  · exact False.elim (hc (by simp [h]))
  exact ⟨star x,hi.1 x hx,by simpa, a⁻¹,inv_pos.mpr ha,inv_lt_one_of_one_lt₀ h,
    star_reciprocal hs (gram_orth hr) ha.ne' e⟩

theorem isotropic_mode {H : Coeff k} (ho : Hᵀ * H = 1)
    {x : CVec k} {a : ℝ} (ha : 0 < a) (hlt : a < 1) (he : H *ᵥ x = (a : ℂ) • x) :
    x ⬝ᵥ x = 0 := by
  have h := unit_pairing ho x x
  rw [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at h
  have hne : (a : ℂ) * a ≠ 1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_one]
    exact Complex.ofReal_injective.ne ((mul_lt_one_of_nonneg_of_lt_one_left ha.le hlt hlt.le).ne)
  exact (mul_eq_zero.mp (show ((a : ℂ)*a - 1) * (x ⬝ᵥ x) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hne)

end Monitoring.Frame
