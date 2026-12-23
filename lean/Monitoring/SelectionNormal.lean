import Monitoring.SelectionScale

/-! A single choice of both Majorana changes of basis and the occupation
ratios for a measurable record field. The choices depend only on K. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Set MeasureTheory

variable {k : ℕ} {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

def rowsOf {D : Type*} (K : Operator D) : Rows D ℂ := fun a b => K a b

theorem normal_selection (W : I → Operator (Occ k)) :
    ∃ g : Rows (Occ k) ℂ → Parameters W, Measurable g ∧
      ∀ M ∈ closure (admits W), Matrix.of M = (scale M : ℂ) • normal W (g M) := by
  obtain ⟨g,hg,eq⟩ := forms_lift W norm_measurable
  refine ⟨g,hg,fun M hc => ?_⟩
  by_cases h : M = 0
  · subst M
    have e : scale (0 : Rows (Occ k) ℂ) = 0 := by simp [scale]
    rw [e,Complex.ofReal_zero,zero_smul]
    rfl
  exact (normalize_form W h _).mpr (eq M (subset_closure (norm_mem W h hc)))

/-- On a common full-measure set, the scale is the operator norm and the
two unitaries and all the site ratios come from the same measurable map. -/
theorem measurable_normal_form (W : I → Operator (Occ k)) {ξ : Measure Ω}
    {K : Ω → Operator (Occ k)} (hk : entrywise K)
    (hcl : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits W)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters W, Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) •
        (Matrix.of (t ω).1.val.1 * occDiag (t ω).2.2 * (Matrix.of (t ω).2.1.val.1)ᴴ) := by
  have hm : Measurable (fun ω => rowsOf (K ω)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ (hk i)
  obtain ⟨g,hg,eq⟩ := normal_selection W
  exact ⟨continuous_scale.measurable.comp hm,fun ω => g (rowsOf (K ω)),hg.comp hm,
    hcl.mono (fun ω hω => eq _ hω)⟩

/-- Occupation coordinates for the Majorana operators, with no spectator. -/
def chainMajorana (u : Mode k) : Operator (Occ k) :=
  Matrix.of fun a b => majorana Unit u (a,()) (b,())

theorem measurable_majorana_form {ξ : Measure Ω} {K : Ω → Operator (Occ k)}
    (hk : entrywise K)
    (hcl : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) :=
  measurable_normal_form chainMajorana hk hcl

end Monitoring.Frame
