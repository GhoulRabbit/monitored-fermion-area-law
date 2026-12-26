import RefineLayers
import BondMultiSplice

/-! # Coupling on each individual physical slab suffices -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology Bond
variable {Ω : Type} [MeasurableSpace Ω] {η : ℕ → Measure Ω} [∀ r, SigmaFinite (η r)]
    {I : Type*} [DecidableEq I] {m n N : ℕ} {A : ℕ → ℕ → Finset I}
    {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

theorem product_compared (d : Ω)
    (h : ∀ r ≤ N, Compared (η r) (fun j => stage (A j) (U j) r)) :
    Compared (Measure.pi fun i : Fin (N+1) => η i.val)
      (evolution A (fun j => liftLayer N (U j)) N) := by
  rw [← prefixLaw_full N η d]
  let W := fun j => stage (A j) (U j)
  let V := fun j => stage (A j) (liftLayer N (U j))
  apply compared_layers (W:=V) (Q:=recordLaw N η)
  · intro r hr
    exact (h r hr).pull (eval_diagonal (η r) ⟨min r N,by omega⟩)
  intro i j _
  have he : select V j i = liftLayer N (select W j i) := by
    funext r u ω
    simp only [select,V,W,stage,liftLayer]
    split <;> rfl
  rw [he]
  exact product_independent N η d _

def refinement_of_layers (d : Ω)
    (h : ∀ r ≤ N, Resolution (η r) (fun j => stage (A j) (U j) r)) :
    Refinement (Measure.pi fun i : Fin (N+1) => η i.val)
      (evolution A (fun j => liftLayer N (U j)) N) :=
  (product_compared d (fun r hr => (h r hr).compared)).refinement

end Monitoring.Refine
