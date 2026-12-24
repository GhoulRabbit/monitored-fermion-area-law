import Monitoring.FormPlane

/-! Orthogonal iteration on the residual invariant subspace. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset Module
variable {k : ℕ}

theorem orthogonal_planes {R : Coeff k} (hr : Rᵀ * R = 1) (m : ℕ) (U : PlaneSpace k)
    (hi : spectralSpace (Rᴴ * R) U) (hd : 2*m ≤ finrank ℂ U) :
    ∃ (P : Fin m → Bool → CVec k) (a : Fin m → ℝ),
      (∀ i b, P i b ∈ U ∧ star (P i b) = P i b) ∧
      (∀ i b j c, P i b ⬝ᵥ P j c = if j = i ∧ c = b then 1 else 0) ∧
      ∀ i, 0 < a i ∧ a i ≤ 1 ∧
        (Rᴴ * R) *ᵥ polar (P i false) (P i true) = (a i : ℂ) • polar (P i false) (P i true) := by
  induction m generalizing U with
  | zero => exact ⟨Fin.elim0,Fin.elim0,by simp⟩
  | succ m ih =>
    obtain ⟨p⟩ := split_plane hr hi (by omega)
    let U' := cut (cut U p.x) p.y
    have hd' : 2*m ≤ finrank ℂ U' := by
      have e := cut_rank U p.x
      have f := cut_rank (cut U p.x) p.y
      unfold U'
      omega
    obtain ⟨P,a,hp,ho,he⟩ := ih U' (complement_stable hr hi p) hd'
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

end Monitoring.Frame
