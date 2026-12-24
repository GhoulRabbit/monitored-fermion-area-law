import Monitoring.SelectionQuadratic

/-! Coordinates in the Majorana span, including the real form. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

def lin (u : Mode k → ℂ) : Mat k := ∑ a, u a • chainMajorana a

theorem coords {X : Mat k} (h : X ∈ modes k) : ∃ u, X = lin u := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨fun j => if j = i then 1 else 0,?_⟩
    simp [lin,ite_smul]
  | zero => exact ⟨0,by simp [lin]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,by simp [lin,add_smul,Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨c • a,by simp [lin,Finset.smul_sum,smul_smul]⟩

theorem car_single (u : Mode k → ℂ) (j : Mode k) :
    lin u * chainMajorana j + chainMajorana j * lin u =
    u j • (1 + 1 : Mat k) := by
  rw [lin,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  have h (i : Mode k) :
      (u i • chainMajorana i) * chainMajorana j +
      chainMajorana j * (u i • chainMajorana i) =
      if j = i then u i • (1 + 1 : Mat k) else 0 := by
    rw [smul_mul_assoc,mul_smul_comm,← smul_add,chain_relations]
    split_ifs <;> simp
  simp_rw [h]
  simp

theorem car_lin (u v : Mode k → ℂ) :
    lin u * lin v + lin v * lin u = (∑ j, u j * v j) • (1 + 1 : Mat k) := by
  unfold lin at *
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,smul_mul_assoc,← smul_add,← lin,car_single,smul_smul,mul_comm]

theorem smul_two_inj {a b : ℂ} (h : a • (1+1 : Mat k) = b • (1+1 : Mat k)) :
    a = b := by
  have h' := congrArg (fun M => M ∅ ∅) h
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,smul_eq_mul] at h'
  exact mul_right_cancel₀ (by norm_num : (1:ℂ)+1 ≠ 0) h'

theorem lin_injective : Function.Injective (lin (k := k)) := by
  intro u v h
  funext j
  refine smul_two_inj (k := k) ?_
  rw [← car_single,← car_single,h]

theorem lin_star (u : Mode k → ℂ) : (lin u)ᴴ = lin (fun i => star (u i)) := by
  simp only [lin,conjTranspose_sum,conjTranspose_smul,chain_star]

theorem real_coords {X : Mat k} (hm : X ∈ modes k) (hs : Xᴴ = X) :
    ∃ v : Mode k → ℝ, X = lin (fun i => v i) := by
  obtain ⟨u,rfl⟩ := coords hm
  rw [lin_star] at hs
  have e := lin_injective hs
  refine ⟨fun i => (u i).re,congrArg lin ?_⟩
  funext i
  exact (Complex.conj_eq_iff_re.mp (congrFun e i)).symm

end Monitoring.Frame
