import Monitoring.FormCut

/-! Splitting off one real orthonormal plane. The identity case allows arbitrary axes. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset Module
variable {k : ℕ}

def polar (x y : CVec k) : CVec k := x - Complex.I • y

structure SpectralPair (H : Coeff k) (U : PlaneSpace k) where
  x : CVec k
  y : CVec k
  hx : x ∈ U
  hy : y ∈ U
  sx : star x = x
  sy : star y = y
  xx : x ⬝ᵥ x = 1
  xy : x ⬝ᵥ y = 0
  yy : y ⬝ᵥ y = 1
  a : ℝ
  pos : 0 < a
  le : a ≤ 1
  eig : H *ᵥ polar x y = (a : ℂ) • polar x y

theorem from_isotropic {H : Coeff k} {U : PlaneSpace k} (hi : spectralSpace H U)
    {v : CVec k} (hv : v ∈ U) (hn : v ≠ 0) (h0 : v ⬝ᵥ v = 0)
    {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (he : H *ᵥ v = (a : ℂ) • v) :
    Nonempty (SpectralPair H U) := by
  obtain ⟨s,hs⟩ := scaled_length hn (show (0:ℝ) < 1/2 by norm_num)
  let z := (s : ℂ) • v
  have hz : z ∈ U := U.smul_mem _ hv
  have zz : z ⬝ᵥ z = 0 := by
    rw [show z = (s : ℂ) • v from rfl,smul_dotProduct,dotProduct_smul,h0,smul_zero,smul_zero]
  have ss : star z ⬝ᵥ star z = 0 := by rw [star_dotProduct,star_star,zz,star_zero]
  have sz : star z ⬝ᵥ z = (1:ℂ)/2 := by simpa [z] using hs
  have zs : z ⬝ᵥ star z = (1:ℂ)/2 := (dotProduct_comm _ _).trans sz
  let x := z + star z
  let y := Complex.I • (z - star z)
  have ep : polar x y = (2 : ℂ) • z := by
    rw [polar,show y = Complex.I • (z - star z) from rfl,smul_smul,← sq,
      Complex.I_sq,neg_one_smul,sub_neg_eq_add,two_smul]
    unfold x
    abel
  refine ⟨⟨x,y,U.add_mem hz (hi.1 _ hz),U.smul_mem _ (U.sub_mem hz (hi.1 _ hz)),
    ?_,?_,?_,?_,?_,a,ha,h1,?_⟩⟩
  · simp [x,add_comm]
  · rw [show y = Complex.I • (z - star z) from rfl,star_smul,star_sub,star_star,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  · norm_num [x,add_dotProduct,dotProduct_add,zz,ss,sz,zs]
  · norm_num [x,y,add_dotProduct,dotProduct_sub,dotProduct_smul,zz,ss,sz,zs]
  · simp only [y,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,
      zz,ss,sz,zs,smul_eq_mul]
    rw [← mul_sub,← mul_assoc,← sq,Complex.I_sq]
    norm_num
  · rw [ep,mulVec_smul]
    unfold z
    rw [mulVec_smul,he,smul_comm (s : ℂ) (a : ℂ),smul_comm (2 : ℂ) (a : ℂ)]

theorem split_plane {R : Coeff k} (hr : Rᵀ * R = 1) {U : PlaneSpace k}
    (hi : spectralSpace (Rᴴ * R) U) (hd : 2 ≤ finrank ℂ U) :
    Nonempty (SpectralPair (Rᴴ * R) U) := by
  by_cases h : ∀ u ∈ U, (Rᴴ * R) *ᵥ u = u
  · obtain ⟨x,hx,sx,nx⟩ := real_unit hi.1 (by omega)
    obtain ⟨y,hy,sy,ny⟩ := real_unit (real_cut hi.1 sx) (by have := cut_rank U x; omega)
    obtain ⟨hu,xy⟩ := mem_cut.mp hy
    refine ⟨⟨x,y,hx,hu,sx,sy,nx,xy,ny,1,zero_lt_one,le_rfl,?_⟩⟩
    rw [polar,h _ (U.sub_mem hx (U.smul_mem Complex.I hu)),Complex.ofReal_one,one_smul]
  push_neg at h
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨x,hx,hn,a,ha,hl,eq⟩ := contracting_mode hr hi hu he
  exact from_isotropic hi hx hn (isotropic_mode (gram_orth hr) ha hl eq) ha hl.le eq

theorem complement_stable {R : Coeff k} (hr : Rᵀ * R = 1) {U : PlaneSpace k}
    (hi : spectralSpace (Rᴴ * R) U) (p : SpectralPair (Rᴴ * R) U) :
    spectralSpace (Rᴴ * R) (cut (cut U p.x) p.y) := by
  refine ⟨real_cut (real_cut hi.1 p.sx) p.sy,?_⟩
  intro z hz
  obtain ⟨hzx,hy⟩ := mem_cut.mp hz
  obtain ⟨hu,hx⟩ := mem_cut.mp hzx
  let H := Rᴴ * R
  have hs : Hᴴ = H := by simp [H]
  have ne : (p.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.pos.ne'
  have h := unit_pairing (gram_orth hr) (polar p.x p.y) z
  rw [p.eig,smul_dotProduct,smul_eq_mul] at h
  have fi : polar p.x p.y ⬝ᵥ z = 0 := by
    rw [polar,sub_dotProduct,smul_dotProduct,hx,hy,smul_zero,sub_self]
  rw [fi] at h
  have f := (mul_eq_zero.mp h).resolve_left ne
  rw [polar,sub_dotProduct,smul_dotProduct,smul_eq_mul] at f
  have sx : star (polar p.x p.y) = p.x + Complex.I • p.y := by
    rw [polar,star_sub,star_smul,p.sx,p.sy,Complex.star_def,Complex.conj_I,
      neg_smul,sub_neg_eq_add]
  have hh := star_swap hs (polar p.x p.y) z
  rw [show H *ᵥ polar p.x p.y = _ from p.eig,star_smul,sx,smul_dotProduct,
    add_dotProduct,smul_dotProduct,hx,hy,smul_zero,add_zero,smul_zero,
    add_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  refine mem_cut.mpr ⟨mem_cut.mpr ⟨hi.2 _ hu,?_⟩,?_⟩
  · change p.x ⬝ᵥ H *ᵥ z = 0
    change p.x ⬝ᵥ H *ᵥ z - Complex.I * (p.y ⬝ᵥ H *ᵥ z) = 0 at f
    linear_combination (f - hh) / 2
  · apply mul_left_cancel₀ Complex.I_ne_zero
    rw [mul_zero]
    change Complex.I * (p.y ⬝ᵥ H *ᵥ z) = 0
    change p.x ⬝ᵥ H *ᵥ z - Complex.I * (p.y ⬝ᵥ H *ᵥ z) = 0 at f
    linear_combination -(f + hh) / 2

end Monitoring.Frame
