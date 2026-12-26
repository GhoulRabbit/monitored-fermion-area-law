import BondInitial

/-! Reduction to the law of a single independent layer. Prefix measures
need not be probability measures after time zero. This includes
counting measure on the projective outcomes. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}
    [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}

def independentLayers (ξ η : ℕ → Measure Ω) (U : ℕ → (I → ℂ) → Ω → Mat k) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∃ f : Ω × Ω → Ω, MeasurePreserving f ((ξ m).prod (η m)) (ξ (m+1)) ∧
    (∀ u p, U m u (f p) = U m u p.2) ∧ ∀ j < m, ∀ u p, U j u (f p) = U j u p.1

omit [MeasurableSpace Ω] [Fintype I] [DecidableEq J] [Fintype J] in
theorem parity_point {D : Type*} {F : (I → ℂ) → Ω → Operator D} {x y : Ω}
    (he : ∀ u, F u x = F u y) (s : Finset I) (l : List I) (u : I → ℂ) :
    byParity s l F u x = byParity s l F u y := by
  induction l generalizing F with
  | nil => exact he u
  | cons i l ih =>
    rw [byParity]
    apply ih
    intro z
    simp only [markedEdge,parityBond,he]

omit [MeasurableSpace Ω] in
theorem restricted_point {x y : Ω} {m : ℕ}
    (he : ∀ u, U m u x = U m u y) (t : Finset (Key n k I)) (g : Tape k I n) :
    restricted J ends A U t g m x = restricted J ends A U t g m y := by
  unfold restricted slice
  refine congrArg (through _ _ _) (parity_point ?_ _ _ _)
  intro u
  simp only [bondPair,he]

theorem independentLayers.restricted {m : ℕ} (hi : independentLayers ξ η U n) (hm : m < n+1) :
    fresh ξ η (Bond.restricted J ends A U t g) m := by
  obtain ⟨f,hf,hu,hp⟩ := hi m (by omega)
  exact ⟨f,hf,fun p => restricted_point (fun u => hu u p) t g,
    fun j hj p => restricted_point (fun u => hp j hj u p) t g⟩

variable [NeZero k] {x h ν a : ℝ}

def layerCharge (ends : I → Occ k) (x h ν a : ℝ) (t : Finset (Key n k I)) (j : ℕ) :=
  ∏ c ∈ t, ∏ b ∈ (decode ends c).1 with b.time.val = j, localCharge Tile.used Tile.odd x h ν a b

omit [MeasurableSpace Ω] in
theorem layer_product :
    (∏ j ∈ range (n+1), layerCharge ends x h ν a t j) =
    ∏ c ∈ t, ∏ b ∈ (decode ends c).1, localCharge Tile.used Tile.odd x h ν a b := by
  unfold layerCharge
  rw [prod_comm]
  refine prod_congr rfl fun c _ => ?_
  exact prod_fiberwise_of_maps_to (fun i hi => mem_range.mpr i.time.isLt) _

def layerPrice (J : Type*) [Fintype J] [DecidableEq J]
    (ends : I → Occ k) (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k)
    (n : ℕ) (η : ℕ → Measure Ω) (x h ν a : ℝ) : Prop :=
  ∀ g ∈ (tape J A U n).live, ∀ t ⊆ marks ends univ g, t.Nonempty → ∀ m ≤ n,
    ∀ X, recordPrice (η m) (fun ω => applyTwin (restricted J ends A U t g m ω) X)
      (layerCharge ends x h ν a t m * schmidtSum X)

end Monitoring.Bond
