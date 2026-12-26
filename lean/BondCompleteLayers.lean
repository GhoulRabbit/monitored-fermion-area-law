import BondGram

/-! No whole-grid trace-preservation hypothesis is required when
the physical switch is complete on each individual layer. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Frame Clip Sector MeasureTheory Approximation
variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] {k N : ℕ}
    {ξ η : ℕ → Measure Ω} [∀ m, SFinite (ξ m)] [∀ m, SFinite (η m)]
    [IsProbabilityMeasure (ξ 0)]
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}

def past (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) :
    ℕ → Ω → Mat k
  | 0 => fun _ => 1
  | n+1 => series (stage A U) n

omit [MeasurableSpace Ω] in
theorem past_next (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k) (m : ℕ) :
    past A U (m+1) = fun ω => stage A U m ω * past A U m ω := by
  cases m with
  | zero => simp [past,series]
  | succ m => rfl

omit [MeasurableSpace Ω] in
theorem past_depends (A : ℕ → Finset I) {m : ℕ} {p q : Ω}
    (hp : ∀ r < m, ∀ u, U r u p = U r u q) :
    past A U m p = past A U m q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [past_next,stage,hp m (by omega),ih (fun r hr => hp r (by omega))]

theorem complete_layers (hi : independentLayers ξ η U N)
    (hc : ∀ m ≤ N, Sector.complete (η m) (stage A U m)) :
    Sector.complete (ξ (N+1)) (series (stage A U) N) := by
  suffices ∀ m ≤ N+1, Sector.complete (ξ m) (past A U m) from this _ le_rfl
  intro m hm
  induction m with
  | zero =>
    exact ⟨constant_entries _,fun i j => by simp [past,integrable_const]⟩
  | succ m ih =>
    obtain ⟨f,hf,hl,hp⟩ := hi m (by omega)
    rw [past_next]
    exact complete_refresh hf (fun p => past_depends A (fun r hr u => hp r hr u p))
      (fun p => hl _ p) (ih (by omega)) (hc m (by omega))

end Monitoring.Bond
