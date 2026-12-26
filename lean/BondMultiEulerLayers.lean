import BondMultiEulerStrong
import RefineAlmostWord
import RefineProductLayers

/-! Conditional Itô/Euler comparisons are stable under sequential application
of independent slabs, including unnormalized label measures. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}
open Bond ProbabilityTheory

variable {A B C D : ℕ → Ω → Mat k}

theorem Matched.pull {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} {g : Λ → Ω}
    (h : Matched ξ A B) (hg : MeasurePreserving g ρ ξ) :
    Matched ρ (fun n w => A n (g w)) (fun n w => B n (g w)) := by
  obtain ⟨E,he,hp⟩ := h
  exact ⟨E,he,fun n => (hp n).pull hg⟩

variable [SFinite ξ] [SFinite η]

theorem Matched.compose (h : Matched ξ A B) (a : Matched η C D)
    (hf : ∀ n, ∃ f : Ω × Ω → Ω, MeasurePreserving f (ξ.prod η) μ ∧
      (∀ p, A n (f p) = A n p.1) ∧ (∀ p, B n (f p) = B n p.1) ∧
      (∀ p, C n (f p) = C n p.2) ∧ (∀ p, D n (f p) = D n p.2)) :
    Matched μ (fun n ω => C n ω * A n ω) (fun n ω => D n ω * B n ω) := by
  obtain ⟨E,he,hp⟩ := h
  obtain ⟨F,hd,hq⟩ := a
  refine ⟨fun n => E n + (1+E n)*(dim k ^ 2 * F n),?_,?_⟩
  · simpa using he.add ((he.const_add 1).mul (hd.const_mul (dim k ^ 2)))
  intro n
  obtain ⟨f,hi,h₁,h₂,h₃,h₄⟩ := hf n
  exact (hp n).refresh (hq n) hi h₁ h₂ h₃ h₄

section
variable {P Q : ℕ → Measure Ω} [∀ r, SFinite (P r)] [∀ r, SFinite (Q r)]
    [IsProbabilityMeasure (P 0)] {N : ℕ} {W V : ℕ → ℕ → Ω → Mat k}

def pairedWord (W V : ℕ → ℕ → Ω → Mat k) (n r : ℕ) (u : Bool → ℂ) :=
  if u true = 1 then W n r else V n r

theorem matched_layers
    (h : ∀ r ≤ N, Matched (Q r) (fun n => W n r) (fun n => V n r))
    (hi : ∀ n, independentLayers P Q (pairedWord W V n) N) :
    Matched (P (N+1)) (fun n => series (W n) N) (fun n => series (V n) N) := by
  suffices ∀ s ≤ N+1, Matched (P s) (fun n => partialWord (W n) s)
      (fun n => partialWord (V n) s) from this _ le_rfl
  intro s hs
  induction s with
  | zero => exact ⟨fun _ => 0,tendsto_const_nhds,fun _ => almost_self (one_complete _)⟩
  | succ s ih =>
    simp only [partial_next]
    apply (ih (by omega)).compose (h s (by omega))
    intro n
    obtain ⟨f,hf,hh,hp⟩ := hi n s (by omega)
    refine ⟨f,hf,fun p => partial_congr ?_,fun p => partial_congr ?_,?_,?_⟩
    · intro j hj
      simpa [pairedWord] using hp j hj (fun _ => 1) p
    · intro j hj
      simpa [pairedWord] using hp j hj (fun _ => 0) p
    · simpa [pairedWord] using hh (fun _ => 1)
    · simpa [pairedWord] using hh (fun _ => 0)

end
end Monitoring.Refine
