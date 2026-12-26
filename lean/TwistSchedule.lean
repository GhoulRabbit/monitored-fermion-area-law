import TwistNext

/-! Insert each component at one chosen cut, possibly a different cut for
each component. The ledger records only the ordinary unmarked layer
costs. It has no dependence on the sign or size of the real boost. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory
universe v
variable {k : ℕ} {C J : Type*} [DecidableEq C] [DecidableEq J] [Fintype J]

inductive Schedule (J : Type*) [DecidableEq J] [Fintype J]
    (L : List C) (cut : C → Occ k) :
    {Ω : Type v} → [MeasurableSpace Ω] → Measure Ω → (Ω → Twin k J) →
      (C → Occ k) → Finset C → ℝ → Prop
  | start {Ω : Type v} [MeasurableSpace Ω] {ξ : Measure Ω} {Z : Ω → Twin k J}
      {R : C → Occ k} {t : Finset C} {b : ℝ}
      (hz : recordPrice ξ Z b) (ht : t ⊆ L.toFinset)
      (hc : ∀ c ∈ t, R c = cut c) (ho : ∀ ω, ∀ c ∈ t, oddOn (R c) (Z ω)) :
      Schedule J L cut ξ Z R t b
  | next {Ω Λ : Type v} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
      {Z : Ω → Twin k J} {A : Λ → DoubleOp (Occ k × J)}
      {R S : C → Occ k} {t u : Finset C} {a b : ℝ}
      (prior : Schedule J L cut ξ Z S u b)
      (ht : t ⊆ L.toFinset) (hc : ∀ c ∈ t, R c = cut c) (hd : Disjoint t u)
      (D : Occ k) (hD : ∀ ω, oddOn D (Z ω))
      (ha : 0 ≤ a) (hA : entrywise A)
      (h : ∀ X : Twin k J, oddOn D X →
        recordPrice η (fun y => applyTwin (A y) X) (a * schmidtSum X))
      (he : ∀ y, ∀ c ∈ u, travels (regionG J (R c)) (regionG J (S c)) (A y))
      (ho : ∀ ω y, ∀ c ∈ t, oddOn (R c) (applyTwin (A y) (Z ω))) :
      Schedule J L cut (ξ.prod η) (fun p => applyTwin (A p.2) (Z p.1)) R (t ∪ u) (a*b)
  | relax {Ω : Type v} [MeasurableSpace Ω] {ξ : Measure Ω} {Z : Ω → Twin k J}
      {R : C → Occ k} {t : Finset C} {a b : ℝ}
      (prior : Schedule J L cut ξ Z R t a) (hab : a ≤ b) :
      Schedule J L cut ξ Z R t b

variable {Ω : Type v} [MeasurableSpace Ω] {ξ : Measure Ω} {Z : Ω → Twin k J}
    {L : List C} {cut R : C → Occ k} {t : Finset C} {b : ℝ}

theorem Schedule.estimate (p : Schedule J L cut ξ Z R t b) (hl : L.Nodup) (θ : ℝ) :
    recordPrice ξ (fun ω => applyTwin (bundle J θ R t L) (Z ω))
      ((∏ c ∈ t, markFactor θ (cut c)) * b) := by
  induction p with
  | @start _ _ ξ Z R t b hz ht hc ho =>
    have e := bundle_price θ R t L hl ht hz ho
    rwa [prod_congr (s₂:=t) rfl (fun c h => congrArg (markFactor θ) (hc c h))] at e
  | @next _ _ _ _ ξ η _ _ Z A R S t u a b _ ht hc hd D hD ha hA h he ho ih =>
    have e := bundle_next θ R S L hl ht hd D ih hD ha hA h he ho
    rw [prod_union hd]
    have eq : (∏ c ∈ t, markFactor θ (R c)) = ∏ c ∈ t, markFactor θ (cut c) :=
      prod_congr rfl fun c h => congrArg (markFactor θ) (hc c h)
    rw [eq] at e
    rw [mul_assoc,← mul_assoc _ a b,mul_comm _ a,mul_assoc a]
    exact e
  | relax _ hab ih =>
    exact ⟨ih.1,ih.2.1,ih.2.2.trans (mul_le_mul_of_nonneg_left hab
      (prod_nonneg fun _ _ => markFactor_nonneg _ _))⟩

end Monitoring.Twist
