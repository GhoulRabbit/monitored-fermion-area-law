import Monitoring.SelectionLimit

/-! A word with occupation projections as a limit of words without projections. -/
noncomputable section
namespace Monitoring.Frame
open MeasureTheory Set Filter Topology Matrix

variable {k : ℕ}

def twoValues (i : Fin k) (a b : ℂ) : Operator (Occ k) :=
  diagonal fun I => if i ∈ I then b else a

inductive Step (k : ℕ)
| fixed (op : Operator (Occ k))
| readout (site : Fin k) (empty occupied : ℂ)

def regularize (a : ℂ) (t : ℝ) : ℂ := if a = 0 then (t : ℂ) else a

@[simp] theorem regularize_zero (a : ℂ) : regularize a 0 = a := by
  by_cases h : a = 0 <;> simp [regularize,h]

theorem regularize_cont (a : ℂ) : Continuous (regularize a) := by
  unfold regularize
  by_cases h : a = 0
  · simpa only [regularize,h,if_true] using Complex.continuous_ofReal
  · simpa only [regularize,h,if_false] using (continuous_const (X := ℝ) (y := a))

theorem regularize_ne (a : ℂ) {t : ℝ} (ht : t ≠ 0) : regularize a t ≠ 0 := by
  by_cases h : a = 0 <;> simp [regularize,h,ht]

def Step.run (t : ℝ) : Step k → Operator (Occ k)
| .fixed op => op
| .readout i a b => twoValues i (regularize a t) (regularize b t)

def Step.allowed (R : Set (Operator (Occ k))) : Step k → Prop
| .fixed op => op ∈ R
| .readout _ _ _ => True

theorem Step.run_cont (s : Step k) : Continuous (fun t => s.run t) := by
  cases s with
  | fixed op => exact continuous_const
  | readout i a b =>
    apply continuous_matrix
    intro I J
    by_cases h : I = J
    · subst J
      simp only [run,twoValues,diagonal_apply_eq]
      by_cases hi : i ∈ I
      · simp only [hi,if_true]
        exact regularize_cont b
      · simp only [hi,if_false]
        exact regularize_cont a
    simp only [run,twoValues,diagonal_apply_ne _ h]
    exact continuous_const

def runWord (w : List (Step k)) (t : ℝ) : Operator (Occ k) :=
  (w.map (Step.run t)).prod

theorem continuous_run (w : List (Step k)) : Continuous (runWord w) := by
  induction w with
  | nil => exact continuous_const
  | cons s w ih =>
    simpa only [runWord,List.map_cons,List.prod_cons] using s.run_cont.matrix_mul ih

def allowedMatrix (R : Set (Operator (Occ k))) : Set (Operator (Occ k)) :=
  R ∪ {M | ∃ (i : Fin k) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧ M = twoValues i a b}

theorem run_allowed {R : Set (Operator (Occ k))} {s : Step k} (hs : s.allowed R)
    {t : ℝ} (ht : t ≠ 0) : s.run t ∈ allowedMatrix R := by
  cases s with
  | fixed op => exact Or.inl hs
  | readout i a b => exact Or.inr ⟨i,_,_,regularize_ne a ht,regularize_ne b ht,rfl⟩

/-- This is the remaining deterministic input, restricted to products with
nonzero local amplitudes. -/
def regularForms (R : Set (Operator (Occ k))) : Prop :=
  ∀ l : List (Operator (Occ k)), (∀ A ∈ l, A ∈ allowedMatrix R) →
    rowsOf l.prod ∈ admits chainMajorana

theorem word_closure {R : Set (Operator (Occ k))} (hr : regularForms R)
    {w : List (Step k)} (hw : ∀ s ∈ w, s.allowed R) :
    rowsOf (runWord w 0) ∈ closure (admits chainMajorana) := by
  have h : Continuous (fun t => rowsOf (runWord w t)) :=
    continuous_pi fun I => continuous_pi fun J => (continuous_run w).matrix_elem I J
  apply isClosed_closure.mem_of_tendsto (h.continuousWithinAt (x := 0) (s := {0}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine subset_closure (hr (w.map (Step.run t)) ?_)
  intro A ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  exact run_allowed (hw s hs) ht

/-- A product approximation may have different lengths and different
projections on different records. The matrices of the approximants are
measurable. No measurability of the word representatives is needed. -/
theorem majorana_of_word_approx {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {R : Set (Operator (Occ k))} (hr : regularForms R)
    {F : ℕ → Ω → RecordRows k} {K : Ω → Operator (Occ k)}
    (hk : entrywise K) (hf : ∀ n, AEStronglyMeasurable (F n) ξ)
    (hw : ∀ n, ∀ᵐ ω ∂ξ, ∃ w : List (Step k),
      (∀ s ∈ w, s.allowed R) ∧ F n ω = rowsOf (runWord w 0))
    (hc : Tendsto (fun n => eLpNorm (F n - (fun ω => rowsOf (K ω))) 2 ξ) atTop (𝓝 0)) :
    Measurable (fun ω => scale (rowsOf (K ω))) ∧
    ∃ t : Ω → Parameters (chainMajorana (k := k)), Measurable t ∧
      ∀ᵐ ω ∂ξ, K ω = (scale (rowsOf (K ω)) : ℂ) • normal chainMajorana (t ω) := by
  refine majorana_of_ms hk hf ?_ hc
  intro n
  filter_upwards [hw n] with ω h
  obtain ⟨w,hs,e⟩ := h
  rw [e]
  exact word_closure hr hs

end Monitoring.Frame
