import BondPulse

/-! The same local gate lists supply the site flips, the conserved
regional generators, and membership in the quadratic word class. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame Twist
open scoped Classical
variable {I Ω J : Type*} {k : ℕ} {ends : I → Occ k} {U : (I → ℂ) → Ω → Mat k}

theorem readout_grade (x i : Fin k) (a b : ℂ) :
    grade (atSite x) (twoValues i a b) = twoValues i a b := by
  ext r s
  rw [grade_entries]
  by_cases he : r = s
  · subst s
    cases h : atSite x r <;> simp [h]
  simp [twoValues,diagonal_apply_ne _ he]

theorem pulse.flip {F : (I → ℂ) → Frame.Step k} (h : pulse ends F) (y : I → ℂ) (x : Fin k) :
    (F (toggled (fun e => decide (x ∈ ends e)) y)).run 0 = grade (atSite x) ((F y).run 0) := by
  rcases h with ⟨i,a,b,h⟩|⟨s,a,i,j,h,eq⟩
  · simp only [h,Frame.Step.run,readout_grade]
  simp only [eq,Frame.Step.run,grade_exp,map_sum]
  exact congrArg (NormedSpace.exp ℂ) (sum_congr rfl fun t _ => (h t).flip y x)

theorem gates.flip (h : gates ends U) (x : Fin k) :
    Flip (atSite x) (fun e => decide (x ∈ ends e)) U := by
  intro y ω
  obtain ⟨w,hw,he⟩ := h ω
  rw [he,he]
  clear he
  induction w with
  | nil => simp [runWord,grade_one]
  | cons F w ih =>
    have h1 := (hw F List.mem_cons_self).flip y x
    have h2 := ih (fun G hg => hw G (List.mem_cons_of_mem _ hg))
    simp only [runWord,List.map_cons,List.prod_cons,grade_mul] at h2 ⊢
    rw [h1,h2]

theorem gates.rule [Fintype J] [DecidableEq J] (h : gates ends U) : regionRule J ends U :=
  h.realizes.rule

end Monitoring.Bond
