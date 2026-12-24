import Monitoring.CovShift

/-! Real axes diagonalizing the covariance. The shift makes both
endpoints admissible in the same plane extraction theorem. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Module
open scoped ComplexOrder
variable {k m n : ℕ}

theorem Paired.lower_mode {H : Coeff k} (h : Paired H) {U : PlaneSpace k}
    (hi : spectralSpace H U) {u : CVec k} (hu : u ∈ U) (he : H *ᵥ u ≠ u) :
    ∃ x ∈ U, x ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ a < 1 ∧ H *ᵥ x = (a : ℂ) • x := by
  obtain ⟨x,hx,hn,c,hc,e⟩ := active_eigen h.herm hi.2 hu he
  obtain ⟨a,ha,rfl⟩ := h.real hn e
  rcases lt_trichotomy a 1 with q|q|q
  · exact ⟨x,hx,hn,a,ha,q,e⟩
  · exact False.elim (hc (by simp [q]))
  have nz : star x ≠ 0 := by simpa
  have es := h.star_eigen e
  obtain ⟨b,hb,eb⟩ := h.real nz es
  have eq := Complex.ofReal_injective eb
  exact ⟨star x,hi.1 x hx,nz,2-a,eq.symm ▸ hb,by linarith,es⟩

theorem split_cut {H : Coeff k} (hr : Paired H) {U : PlaneSpace k}
    (hi : spectralSpace H U) (hd : 2 ≤ finrank ℂ U) :
    Nonempty (SpectralPair H U) := by
  by_cases h : ∀ u ∈ U, H *ᵥ u = u
  · obtain ⟨x,hx,sx,nx⟩ := real_unit hi.1 (by omega)
    obtain ⟨y,hy,sy,ny⟩ := real_unit (real_cut hi.1 sx) (by have := cut_rank U x; omega)
    obtain ⟨hu,xy⟩ := mem_cut.mp hy
    refine ⟨⟨x,y,hx,hu,sx,sy,nx,xy,ny,1,zero_lt_one,le_rfl,?_⟩⟩
    rw [polar,h _ (U.sub_mem hx (U.smul_mem Complex.I hu)),Complex.ofReal_one,one_smul]
  push_neg at h
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨x,hx,hn,a,ha,hl,eq⟩ := hr.lower_mode hi hu he
  exact from_isotropic hi hx hn (hr.isotropic hl eq) ha hl.le eq

theorem stable_cut {H : Coeff k} (hr : Paired H) {U : PlaneSpace k}
    (hi : spectralSpace H U) (p : SpectralPair H U) :
    spectralSpace H (cut (cut U p.x) p.y) := by
  refine ⟨real_cut (real_cut hi.1 p.sx) p.sy,?_⟩
  intro z hz
  obtain ⟨hzx,hy⟩ := mem_cut.mp hz
  obtain ⟨hu,hx⟩ := mem_cut.mp hzx
  have h := hr.reflect_pair (polar p.x p.y) z
  rw [p.eig,smul_dotProduct,smul_eq_mul] at h
  have fi : polar p.x p.y ⬝ᵥ z = 0 := by
    rw [polar,sub_dotProduct,smul_dotProduct,hx,hy,smul_zero,sub_self]
  rw [fi,mul_zero,mul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at h
  have f := h
  rw [polar,sub_dotProduct,smul_dotProduct,smul_eq_mul] at f
  have sx : star (polar p.x p.y) = p.x + Complex.I • p.y := by
    rw [polar,star_sub,star_smul,p.sx,p.sy,Complex.star_def,Complex.conj_I,
      neg_smul,sub_neg_eq_add]
  have hh := star_swap hr.herm (polar p.x p.y) z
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



theorem cut_planes {H : Coeff k} (hr : Paired H) (m : ℕ) (U : PlaneSpace k)
    (hi : spectralSpace H U) (hd : 2*m ≤ finrank ℂ U) :
    ∃ (P : Fin m → Bool → CVec k) (a : Fin m → ℝ),
      (∀ i b, P i b ∈ U ∧ star (P i b) = P i b) ∧
      (∀ i b j c, P i b ⬝ᵥ P j c = if j = i ∧ c = b then 1 else 0) ∧
      ∀ i, 0 < a i ∧ a i ≤ 1 ∧
        H *ᵥ polar (P i false) (P i true) = (a i : ℂ) • polar (P i false) (P i true) := by
  induction m generalizing U with
  | zero => exact ⟨Fin.elim0,Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨p⟩ := split_cut hr hi (by omega)
    let U' := cut (cut U p.x) p.y
    have hd' : 2*m ≤ finrank ℂ U' := by
      have e := cut_rank U p.x
      have f := cut_rank (cut U p.x) p.y
      unfold U'
      omega
    obtain ⟨P,a,hp,ho,he⟩ := ih U' (stable_cut hr hi p) hd'
    let v : Bool → CVec k := fun b => if b then p.y else p.x
    have vp (i : Fin m) (c b : Bool) : v b ⬝ᵥ P i c = 0 := by
      have e := mem_cut.mp (hp i c).1
      cases b
      · exact (mem_cut.mp e.1).2
      exact e.2
    refine ⟨Fin.cons v P,Fin.cons p.a a,?_,?_,?_⟩
    · intro i b
      cases i using Fin.cases with
      | zero =>
        cases b
        · exact ⟨p.hx,p.sx⟩
        exact ⟨p.hy,p.sy⟩
      | succ i => exact ⟨(mem_cut.mp (mem_cut.mp (hp i b).1).1).1,(hp i b).2⟩
    · intro i b j c
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          have yx := (dotProduct_comm p.y p.x).trans p.xy
          cases b <;> cases c <;> simp [v,p.xx,p.yy,p.xy,yx]
        | succ j => simp [vp]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [dotProduct_comm]
          simp [vp,Ne.symm (Fin.succ_ne_zero i)]
        | succ j => simpa only [Fin.cons_succ,Fin.succ_inj] using ho i b j c
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨p.pos,p.le,p.eig⟩
      | succ i => exact he i

end Monitoring.Covariance
