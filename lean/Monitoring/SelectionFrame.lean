import Monitoring.SelectionUnit

/-! Orthogonal changes of a prescribed family of operators. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Metric Set

variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

abbrev Change (D I : Type*) := Rows D ℂ × Rows I ℝ

def mix (W : I → Operator D) (R : Rows I ℝ) (i : I) : Operator D :=
  Matrix.of fun a b => ∑ j, (R i j : ℂ) * W j a b

def frames (W : I → Operator D) : Set (Change D I) :=
  (unitSet D ℂ ×ˢ unitSet I ℝ) ∩
    {z | ∀ i, Matrix.of z.1 * W i * (Matrix.of z.1)ᴴ = mix W z.2 i}

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] in
theorem cont_first : Continuous (fun z : Change D I => Matrix.of z.1) :=
  continuous_matrix fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

omit [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem cont_mix (W : I → Operator D) (i : I) :
    Continuous (fun z : Change D I => mix W z.2 i) := by
  apply continuous_matrix
  intro a b
  simp only [mix,of_apply]
  exact continuous_finset_sum _ fun j _ =>
    (Complex.continuous_ofReal.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))).mul continuous_const

theorem compact_frames (W : I → Operator D) : IsCompact (frames W) := by
  apply (compact_unit.prod compact_unit).inter_right
  rw [show {z : Change D I | ∀ i, Matrix.of z.1 * W i * (Matrix.of z.1)ᴴ = mix W z.2 i} =
    ⋂ i, {z : Change D I | Matrix.of z.1 * W i * (Matrix.of z.1)ᴴ = mix W z.2 i} by
      ext; simp]
  exact isClosed_iInter fun i =>
    isClosed_eq ((cont_first.matrix_mul continuous_const).matrix_mul cont_first.matrix_conjTranspose)
      (cont_mix W i)

theorem frames_nonempty (W : I → Operator D) : (frames W).Nonempty := by
  let f : Rows D ℂ := fun i j => (1 : Operator D) i j
  let r : Rows I ℝ := fun i j => (1 : Matrix I I ℝ) i j
  have hf : Matrix.of f = 1 := rfl
  have hr : Matrix.of r = 1 := rfl
  refine ⟨(f,r),⟨?_,?_⟩,?_⟩
  · change Matrix.of f * (Matrix.of f)ᴴ = 1
    simp only [hf,conjTranspose_one,Matrix.mul_one]
  · change Matrix.of r * (Matrix.of r)ᴴ = 1
    simp only [hr,conjTranspose_one,Matrix.mul_one]
  · intro i
    change Matrix.of f * W i * (Matrix.of f)ᴴ = mix W r i
    rw [hf,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    ext a b
    simp only [mix,of_apply]
    rw [Finset.sum_eq_single i]
    · simp [r]
    · intro j _ hji
      simp [r,Matrix.one_apply,Ne.symm hji]
    · simp

end Monitoring.Frame
