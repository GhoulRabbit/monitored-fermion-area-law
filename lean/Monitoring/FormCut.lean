import Monitoring.FormSpectrum

/-! Dimension bounds for successive orthogonal sections. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset Module
open scoped ComplexOrder
variable {k : ℕ}

def pairFunctional (x : CVec k) : CVec k →ₗ[ℂ] ℂ where
  toFun y := x ⬝ᵥ y
  map_add' := dotProduct_add x
  map_smul' c y := dotProduct_smul c x y

def cut (U : PlaneSpace k) (x : CVec k) : PlaneSpace k :=
  U ⊓ LinearMap.ker (pairFunctional x)

theorem mem_cut {U : PlaneSpace k} {x y : CVec k} :
    y ∈ cut U x ↔ y ∈ U ∧ x ⬝ᵥ y = 0 := Iff.rfl

theorem cut_rank (U : PlaneSpace k) (x : CVec k) :
    finrank ℂ U ≤ finrank ℂ (cut U x) + 1 := by
  let f := pairFunctional x
  have e := f.finrank_range_add_finrank_ker
  have b := f.range.finrank_le
  rw [Module.finrank_self] at b
  have t := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker f)
  have s := (U ⊔ (LinearMap.ker f)).finrank_le
  change finrank ℂ U ≤ finrank ℂ (U ⊓ (LinearMap.ker f) : PlaneSpace k) + 1
  omega

theorem real_cut {U : PlaneSpace k} (hu : ∀ y ∈ U, star y ∈ U)
    {x : CVec k} (hx : star x = x) :
    ∀ y ∈ cut U x, star y ∈ cut U x := by
  intro y hy
  obtain ⟨h,hz⟩ := mem_cut.mp hy
  refine mem_cut.mpr ⟨hu _ h,?_⟩
  rw [dotProduct_comm,star_dotProduct,hx,hz,star_zero]

theorem real_line {U : PlaneSpace k} (hu : ∀ y ∈ U, star y ∈ U)
    (hp : 0 < finrank ℂ U) : ∃ x ∈ U, x ≠ 0 ∧ star x = x := by
  have ht : U ≠ ⊥ := by
    intro h
    subst U
    simp at hp
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  by_cases h : x + star x = 0
  · have e : star x = -x := eq_neg_of_add_eq_zero_right h
    refine ⟨Complex.I • x,U.smul_mem _ hx,smul_ne_zero Complex.I_ne_zero hn,?_⟩
    rw [star_smul,e,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
  exact ⟨_,U.add_mem hx (hu _ hx),h,by rw [star_add,star_star,add_comm]⟩

theorem scaled_length {x : CVec k} (hn : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, star ((s : ℂ) • x) ⬝ᵥ ((s : ℂ) • x) = (a : ℂ) := by
  obtain ⟨hp,hq⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hn)
  let b := (star x ⬝ᵥ x).re
  have hb : 0 < b := hp
  have e : star x ⬝ᵥ x = (b : ℂ) := Complex.ext rfl hq.symm
  refine ⟨Real.sqrt (a/b),?_⟩
  rw [star_smul,smul_dotProduct,dotProduct_smul,e,smul_eq_mul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),← Complex.ofReal_mul,div_mul_cancel₀ _ hb.ne']

theorem real_unit {U : PlaneSpace k} (hu : ∀ y ∈ U, star y ∈ U)
    (hp : 0 < finrank ℂ U) : ∃ x ∈ U, star x = x ∧ x ⬝ᵥ x = 1 := by
  obtain ⟨x,hx,hn,he⟩ := real_line hu hp
  obtain ⟨s,hs⟩ := scaled_length hn (show (0:ℝ) < 1 by norm_num)
  have h : star ((s : ℂ) • x) = (s : ℂ) • x := by simp [star_smul,he]
  rw [h,Complex.ofReal_one] at hs
  exact ⟨_,U.smul_mem _ hx,h,hs⟩

end Monitoring.Frame
