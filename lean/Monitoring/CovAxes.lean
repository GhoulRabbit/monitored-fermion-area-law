import Monitoring.CovPlane

/-! A real change of Majorana basis for the left subsystem. Choose
the larger eigenvalue in each complementary pair for the vacuum. -/
noncomputable section
namespace Monitoring.Covariance
open Matrix Finset Frame Clip Module
open scoped ComplexOrder
variable {k m n : ℕ}

theorem floor_of_eigen {H : Coeff k} (hr : Paired H)
    {x : CVec k} (hx : x ≠ 0) {a : ℝ} (he : H *ᵥ x = (a:ℂ) • x) :
    1/2 ≤ a := by
  have hlo := hr.lower x
  rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,he,← sub_smul,dotProduct_smul,smul_eq_mul]
    at hlo
  have h := (Complex.nonneg_iff.mp hlo).1
  have t := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hx)).1
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_sub,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right t).mp h)

theorem axis_complement {H : Coeff k} (hh : Paired (shift H)) {v : CVec k}
    {a : ℝ} (he : shift H *ᵥ v = (a:ℂ) • v) :
    H *ᵥ star v = ((3/2-a:ℝ):ℂ) • star v := by
  have f := hh.star_eigen he
  rw [shift,add_mulVec,smul_mulVec_assoc,one_mulVec] at f
  rw [eq_sub_of_add_eq f,← sub_smul]
  congr 1
  push_cast
  ring

theorem paired_axes {H : Coeff k} (hh : Paired (shift H)) :
    ∃ (X : Axes k) (q : Fin k → ℝ), orthAxes X ∧
      ∀ i, 1/2 ≤ q i ∧ q i ≤ 1 ∧ H *ᵥ pairVector X i = (q i:ℂ) • pairVector X i := by
  have hd : 2*k ≤ finrank ℂ (⊤ : PlaneSpace k) := by
    rw [finrank_top]
    simp [CVec,Mode,finrank_pi,mul_comm]
  obtain ⟨P,a,hp,ho,he⟩ := cut_planes hh k ⊤ (by constructor <;> simp) hd
  let X : Axes k := fun i j => (P i.1 (!i.2) j).re
  have ex (i : Fin k) (b : Bool) (j : Mode k) : (X (i,b) j : ℂ) = P i (!b) j :=
    Complex.conj_eq_iff_re.mp (show star (P i (!b) j) = P i (!b) j from congrFun (hp i (!b)).2 j)
  refine ⟨X,fun i => 3/2-a i,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul,ex,Prod.mk.injEq,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero]
    have e := ho i (!b) j (!c)
    cases b <;> cases c <;> simpa [dotProduct] using e
  intro i
  have h : polar (P i false) (P i true) ≠ 0 := by
    have q : P i false ⬝ᵥ polar (P i false) (P i true) = 1 := by
      rw [polar,dotProduct_sub,dotProduct_smul,ho,ho]
      simp
    intro heq
    simp [heq] at q
  refine ⟨by linarith [(he i).2.1], by linarith [floor_of_eigen hh h (he i).2.2],?_⟩
  have e : pairVector X i = -Complex.I • star (polar (P i false) (P i true)) := by
    rw [polar,star_sub,star_smul,(hp i true).2,(hp i false).2,Complex.star_def,Complex.conj_I]
    funext j
    simp only [pairVector,ex,Bool.not_false,Bool.not_true,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e,mulVec_smul,axis_complement hh (he i).2.2,smul_comm]

end Monitoring.Covariance
