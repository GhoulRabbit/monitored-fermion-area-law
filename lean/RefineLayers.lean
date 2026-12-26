import RefineEvolution
import BondCompleteLayers

/-!
# Fixed finite slabs

Each layer may have its own grid, clock law and coefficient budget.
Only coupling of two resolutions, never of a whole subsequence, is needed.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

def Compared (ξ : Measure Ω) (Z : ℕ → Ω → Mat k) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ n m, n ≤ m → Paired ξ (Z m) (Z n) (E n)

variable {Z : ℕ → Ω → Mat k}

theorem Resolution.compared (h : Resolution ξ Z) : Compared ξ Z := by
  refine ⟨fun n => total k h.C (h.mesh n) h.T (h.rem n),?_,
    fun n m hnm => (h.records n m hnm).paired (h.nonneg n)⟩
  simpa [total] using ((((h.small.const_mul (cellRate k h.C)).mul_const h.T).add
    h.coefficients).const_mul (dim k ^ 2))

def Compared.refinement (h : Compared ξ Z) : Refinement ξ Z :=
  refinement_of_cross (Classical.choose_spec h).1 (Classical.choose_spec h).2

theorem Compared.pull {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} {g : Λ → Ω}
    (h : Compared ξ Z) (hg : MeasurePreserving g ρ ξ) :
    Compared ρ (fun n w => Z n (g w)) := by
  obtain ⟨E,he,hp⟩ := h
  exact ⟨E,he,fun n m hnm => (hp n m hnm).pull hg⟩

theorem Compared.compose [SFinite ξ] [SFinite η] {W : ℕ → Ω → Mat k}
    (h : Compared ξ Z) (a : Compared η W)
    (hf : ∀ n m : ℕ, n ≤ m → ∃ f : Ω × Ω → Ω, MeasurePreserving f (ξ.prod η) μ ∧
      (∀ p, Z m (f p) = Z m p.1) ∧ (∀ p, Z n (f p) = Z n p.1) ∧
      (∀ p, W m (f p) = W m p.2) ∧ (∀ p, W n (f p) = W n p.2)) :
    Compared μ (fun n ω => W n ω * Z n ω) := by
  obtain ⟨E,he,hp⟩ := h
  obtain ⟨D,hd,hq⟩ := a
  refine ⟨fun n => E n + dim k ^ 2 * D n,?_,?_⟩
  · simpa using he.add (hd.const_mul (dim k ^ 2))
  intro n m hnm
  obtain ⟨f,hi,h₁,h₂,h₃,h₄⟩ := hf n m hnm
  exact (hp n m hnm).refresh (hq n m hnm) hi h₁ h₂ h₃ h₄

def select (W : ℕ → ℕ → Ω → Mat k) (m n : ℕ)
    (r : ℕ) (u : Bool → ℂ) := if u true = 1 then W m r else W n r

def partialWord (W : ℕ → Ω → Mat k) : ℕ → Ω → Mat k
  | 0 => fun _ => 1
  | n+1 => series W n

omit [MeasurableSpace Ω] in
theorem partial_next (W : ℕ → Ω → Mat k) (r : ℕ) :
    partialWord W (r+1) = fun ω => W r ω * partialWord W r ω := by
  cases r with
  | zero => simp [partialWord,series]
  | succ r => rfl

omit [MeasurableSpace Ω] in
theorem partial_congr {W : ℕ → Ω → Mat k} {r : ℕ} {x y : Ω}
    (h : ∀ j < r, W j x = W j y) : partialWord W r x = partialWord W r y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [partial_next,h r (by omega),ih (fun j hj => h j (by omega))]

variable {P Q : ℕ → Measure Ω} [∀ r, SFinite (P r)] [∀ r, SFinite (Q r)]
    [IsProbabilityMeasure (P 0)] {N : ℕ} {W : ℕ → ℕ → Ω → Mat k}

theorem compared_layers
    (h : ∀ r ≤ N, Compared (Q r) (fun n => W n r))
    (hi : ∀ n m, n ≤ m → independentLayers P Q (select W m n) N) :
    Compared (P (N+1)) (fun n => series (W n) N) := by
  suffices ∀ s ≤ N+1, Compared (P s) (fun n => partialWord (W n) s) from this _ le_rfl
  intro s hs
  induction s with
  | zero => exact ⟨fun _ => 0,tendsto_const_nhds,fun _ _ _ => paired_self (one_complete _)⟩
  | succ s ih =>
    simp only [partial_next]
    apply (ih (by omega)).compose (h s (by omega))
    intro n m hnm
    obtain ⟨f,hf,hh,hp⟩ := hi n m hnm s (by omega)
    refine ⟨f,hf,fun p => partial_congr ?_,fun p => partial_congr ?_,?_,?_⟩
    · intro j hj
      simpa [select] using hp j hj (fun _ => 1) p
    · intro j hj
      simpa [select] using hp j hj (fun _ => 0) p
    · simpa [select] using hh (fun _ => 1)
    · simpa [select] using hh (fun _ => 0)

end Monitoring.Refine
