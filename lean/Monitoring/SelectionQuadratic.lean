import Monitoring.SelectionSlice

/-! A product-level reduction of the measurable normal-form lemma.
The remaining matrix assertion concerns a single invertible normalizer. -/
noncomputable section
namespace Monitoring.Frame
open MeasureTheory Set Filter Topology Matrix Finset

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

def quadraticGates (k : ℕ) : Set (Mat k) :=
  {A | ∃ (s : ℕ) (a : Fin s → ℂ) (i j : Fin s → Mode k),
      A = NormedSpace.exp ℂ
        (∑ t, a t • (chainMajorana (i t) * chainMajorana (j t)))}

theorem quadratic_regular : ∀ A ∈ quadraticGates k, regular A := by
  rintro A ⟨s,a,i,j,rfl⟩
  exact regular_quadratic univ a i j

def normalized_form_problem (k : ℕ) : Prop :=
  ∀ A : Mat k, regular A → rowsOf A ∈ admits chainMajorana

theorem quadratic_word (hf : normalized_form_problem k)
    {w : List (Step k)} (hw : ∀ s ∈ w, s.allowed (quadraticGates k)) :
    rowsOf (runWord w 0) ∈ closure (admits chainMajorana) :=
  word_closure (regularForms_of_normalizer quadratic_regular hf) hw

theorem measurable_quadratic_limit
    (hf : normalized_form_problem k)
    {F : ℕ → Ω → RecordRows k} {K : Ω → Mat k}
    (hk : entrywise K) (hm : ∀ n, AEStronglyMeasurable (F n) ξ)
    (hw : ∀ n, ∀ᵐ ω ∂ξ, ∃ w : List (Step k),
      (∀ s ∈ w, s.allowed (quadraticGates k)) ∧ F n ω = rowsOf (runWord w 0))
    (hc : Tendsto (fun n => eLpNorm (F n - (fun ω => rowsOf (K ω))) 2 ξ) atTop (𝓝 0)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) :=
  majorana_of_word_approx (regularForms_of_normalizer quadratic_regular hf) hk hm hw hc

end Monitoring.Frame
