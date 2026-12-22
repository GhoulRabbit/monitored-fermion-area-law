import Monitoring.FamilyExpansion
import Monitoring.TwinDecay
import Monitoring.Marks

/-! A trace norm bound from joint estimates on grouped histories. -/
noncomputable section
namespace Monitoring
open Finset Matrix MeasureTheory
variable {C H D J Ω : Type*} [Fintype D] [Fintype J] [DecidableEq D]

omit [DecidableEq D] in
theorem applyTwin_sum (s : Finset C) (F : C → DoubleOp D) (M : Operator D) :
    applyTwin (∑ c ∈ s, F c) M = ∑ c ∈ s, applyTwin (F c) M := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [applyTwin]
  | @insert c s h ih =>
    rw [sum_insert h,sum_insert h,applyTwin_add,ih]

variable [MeasurableSpace Ω] {ξ : Measure Ω}

theorem price_sum (s : Finset C) {F : C → Ω → Matrix D J ℂ} {b : C → ℝ}
    (h : ∀ c ∈ s, recordPrice ξ (F c) (b c)) :
    recordPrice ξ (fun ω => ∑ c ∈ s, F c ω) (∑ c ∈ s, b c) ∧
    ∀ ω, schmidtSum (∑ c ∈ s, F c ω) ≤ ∑ c ∈ s, schmidtSum (F c ω) := by
  have hm : entrywise (fun ω => ∑ c ∈ s, F c ω) := by
    intro i j
    simp only [Matrix.sum_apply]
    exact Finset.measurable_sum _ fun c hc => (h c hc).1 i j
  have hn := fun ω => schmidt_sum s (fun c => F c ω)
  have hi := fun c hc => (h c hc).2.1
  have hj := integrable_finset_sum s hi
  have hk : Integrable (fun ω => schmidtSum (∑ c ∈ s, F c ω)) ξ := by
    apply hj.mono' (measurable_schmidt hm).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (schmidt_nonneg _)]
    exact hn ω
  refine ⟨⟨hm,hk,(integral_mono hk hj hn).trans ?_⟩,hn⟩
  rw [integral_finset_sum _ hi]
  exact Finset.sum_le_sum fun c hc => (h c hc).2.2

def marks_of_sum {s : Finset C} {w : C → ℝ} {U : Finset (Finset C)}
    (hu : U ⊆ s.powerset) (F : Finset C → Ω → Matrix D J ℂ)
    (h : ∀ t ∈ U, recordPrice ξ (F t) (∏ i ∈ t, w i)) :
    Marks s w ξ (fun ω => schmidtSum (∑ t ∈ U, F t ω)) where
  families := U
  compat := hu
  bound := fun t ω => schmidtSum (F t ω)
  decomp := Filter.Eventually.of_forall (price_sum U h).2
  fin := (price_sum U h).1.2.1
  each := fun t ht => (h t ht).2.1
  price := fun t ht => (h t ht).2.2

variable [DecidableEq J] [DecidableEq C] {k : ℕ}

def groupedVector (R : C → Occ k) (l : List C) (S : Finset H) (p : H → Finset C)
    (s : H → Occ k) (z : ℂ) (U : H → Ω → DoubleOp (Occ k × J)) (X : Twin k J)
    (t : Finset C) (ω : Ω) : Twin k J :=
  applyTwin (chosenProduct (fun i => markedOp z (regionG J (R i))) t l *
    ∑ h ∈ S with t ⊆ p h, sector J (s h) * U h ω) X

def marks_of_histories (A : Occ k) (R : C → Occ k) (l : List C)
    (S : Finset H) (p : H → Finset C) (s : H → Occ k) (hl : l.Nodup)
    (hd : ∀ h ∈ S, ((activeList l (p h)).toFinset : Set C).PairwiseDisjoint R)
    (hu : ∀ h ∈ S, (activeList l (p h)).toFinset.biUnion R = A ∩ s h)
    (z : ℂ) (U : H → Ω → DoubleOp (Occ k × J)) (X : Twin k J)
    (V : Ω → DoubleOp (Occ k × J)) (he : ∀ ω, V ω = ∑ h ∈ S, sector J (s h) * U h ω)
    (w : C → ℝ) (hb : ∀ t ∈ supported l S p,
      recordPrice ξ (groupedVector R l S p s z U X t) (∏ i ∈ t, w i)) :
    Marks l.toFinset w ξ
      (fun ω => schmidtSum (applyTwin (NormedSpace.exp ℂ (z • regionG J A))
        (applyTwin (V ω) X))) := by
  have e (ω : Ω) : applyTwin (NormedSpace.exp ℂ (z • regionG J A)) (applyTwin (V ω) X) =
      ∑ t ∈ supported l S p, groupedVector R l S p s z U X t ω := by
    rw [he,← applyTwin_mul,grouped_history A R l S p s hl hd hu z (fun h => U h ω),applyTwin_sum]
    rfl
  simp only [e]
  exact marks_of_sum (supported_subset l S p) _ hb

end Monitoring
