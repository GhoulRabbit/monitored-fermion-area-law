import Monitoring.SelectionGates

/-! Closure of the two-sided Majorana span condition under finite products. -/
noncomputable section
namespace Monitoring.Frame
open Matrix

variable {k : ℕ}

def regular (D : Operator (Occ k)) : Prop := IsUnit D ∧ moves D ∧ moves Dᴴ

theorem regular.mul {A B : Operator (Occ k)} (ha : regular A) (hb : regular B) :
    regular (A * B) :=
  ⟨ha.1.mul hb.1,ha.2.1.mul hb.2.1,by rw [conjTranspose_mul];exact hb.2.2.mul ha.2.2⟩

theorem regular_one : regular (1 : Operator (Occ k)) := by
  have h : moves (1 : Operator (Occ k)) := fun X hx => ⟨X,hx,by simp⟩
  exact ⟨isUnit_one,h,by simpa only [conjTranspose_one]⟩

theorem readout_inv (i : Fin k) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    twoValues i a b * twoValues i a⁻¹ b⁻¹ = 1 := by
  ext I J
  by_cases he : I = J
  · subst J
    by_cases hi : i ∈ I <;> simp [twoValues,diagonal_mul,hi,ha,hb]
  simp [twoValues,diagonal_mul,diagonal_apply_ne _ he,Matrix.one_apply,he]

theorem regular_readout (i : Fin k) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    regular (twoValues i a b) := by
  have right : twoValues i a⁻¹ b⁻¹ * twoValues i a b = 1 := by
    simpa only [inv_inv] using readout_inv i (inv_ne_zero ha) (inv_ne_zero hb)
  refine ⟨⟨⟨_,_,readout_inv i ha hb,right⟩,rfl⟩,readout_moves i ha hb,?_⟩
  have h : (twoValues i a b)ᴴ = twoValues i (star a) (star b) := by
    ext I J
    by_cases e : I = J
    · subst J
      by_cases hi : i ∈ I <;> simp [twoValues,hi]
    simp [twoValues,conjTranspose_apply,diagonal_apply_ne _ e,diagonal_apply_ne _ (Ne.symm e)]
  rw [h]
  exact readout_moves i (by simpa using ha) (by simpa using hb)

theorem regular_product {R : Set (Operator (Occ k))} (hr : ∀ X ∈ R, regular X)
    {w : List (Operator (Occ k))} (hw : ∀ A ∈ w, A ∈ allowedMatrix R) : regular w.prod := by
  induction w with
  | nil => exact regular_one
  | cons x l ih =>
    rw [List.prod_cons]
    have h : regular x := by
      rcases hw x (List.mem_cons_self) with h|⟨i,a,b,ha,hb,rfl⟩
      · exact hr x h
      exact regular_readout i ha hb
    exact h.mul (ih fun a ha => hw a (List.mem_cons_of_mem x ha))

theorem regularForms_of_normalizer {R : Set (Operator (Occ k))} (hr : ∀ X ∈ R, regular X)
    (hf : ∀ A : Operator (Occ k), regular A → rowsOf A ∈ admits chainMajorana) :
    regularForms R := fun _ hw => hf _ (regular_product hr hw)

end Monitoring.Frame
