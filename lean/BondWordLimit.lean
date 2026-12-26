import BondGlobal
import BondWord

/-! The global finite word and region conservation come from the same
local gate lists, even with singular outcomes. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Approximation
open scoped Classical
variable {I Ω : Type*} [DecidableEq I] {k : ℕ} {ends : I → Occ k}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}

omit [DecidableEq I] in
theorem realizes.all {W : (I → ℂ) → Ω → Mat k} (hw : realizes ends W)
    (u : I → ℂ) (ω : Ω) :
    ∃ w : List (Frame.Step k), (∀ s ∈ w, s.allowed (quadraticGates k)) ∧ W u ω = runWord w 0 := by
  obtain ⟨w,hs,he⟩ := hw u ω
  refine ⟨w,?_,he⟩
  intro s h
  have hn := hs s h
  cases s with
  | fixed B => exact gate_subset hn
  | readout _ _ _ => trivial

theorem series_word {N : ℕ} (hw : ∀ r ≤ N, realizes ends (U r)) (ω : Ω) :
    ∃ w : List (Frame.Step k), (∀ s ∈ w, s.allowed (quadraticGates k)) ∧
      series (stage A U) N ω = runWord w 0 := by
  induction N with
  | zero => exact (hw 0 le_rfl).all _ ω
  | succ m ih =>
    obtain ⟨s,hs,he⟩ := (hw _ le_rfl).all (activate (A (m+1))) ω
    obtain ⟨t,ht,he'⟩ := ih (fun r hr => hw r (by omega))
    refine ⟨s ++ t,fun i hi => (List.mem_append.mp hi).elim (hs i) (ht i),?_⟩
    rw [series]
    change U (m+1) (activate (A (m+1))) ω * _ = _
    rw [he,he']
    simp [runWord]

theorem realizes.words {m n N : ℕ} [MeasurableSpace Ω] {ξ : Measure Ω}
    {G : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)} {E : I → Occ (m+n)}
    (B : ℕ → ℕ → Finset I)
    (hw : ∀ j r, r ≤ N → realizes E (G j r)) :
    Approximation.words ξ (evolution B G N) :=
  fun j => Filter.Eventually.of_forall (series_word (A:=B j) (hw j))

end Monitoring.Bond
