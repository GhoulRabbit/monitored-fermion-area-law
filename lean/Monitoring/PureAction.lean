import Monitoring.PureRank
import Monitoring.PureProduct

/-! An input frame vacuum stays a scalar multiple of a frame vacuum
after an arbitrary admissible record, including singular projections. -/
noncomputable section
namespace Monitoring.Pure
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder
variable {k m n : ℕ} {E : Type*} [Fintype E]

theorem empty_projector (k : ℕ) :
    emptyState k * (emptyState k)ᴴ = Frame.weight (fun _ : Fin k => 0) := by
  ext I J
  by_cases h : I = ∅
  · subst I
    by_cases g : J = ∅ <;>
      simp [emptyState,Matrix.mul_apply,Frame.weight,diagonal_apply,g,Ne.symm]
  have hh : (∏ _i ∈ I, (0:ℂ)) = 0 := by
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact prod_eq_zero hi rfl
  simp [emptyState,Matrix.mul_apply,Frame.weight,diagonal_apply,h,hh]

theorem preserves {A : Mat k} (h : rowsOf A ∈ closure (admits chainMajorana))
    (P : Oriented k) : ∃ Q : Oriented k, ∃ c : ℂ, A * reference P = c • reference Q := by
  have ha : approximable (injected (A * reference P)) := by
    rw [injected,reference,← Matrix.mul_assoc,Matrix.mul_assoc,empty_projector]
    exact (((approx_iff A).mpr h).mul (approximable.of_regular
      (regular_frame P))).mul (approx_diagonal _)
  obtain ⟨g,_,eq⟩ := normal_selection (chainMajorana (k:=k))
  let M := injected (A * reference P)
  have he : M = (scale (rowsOf M) : ℂ) • normal chainMajorana (g (rowsOf M)) :=
    eq (rowsOf M) ha.mem
  exact ⟨_,concentrated he⟩

end Monitoring.Pure
