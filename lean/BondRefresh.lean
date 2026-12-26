import BondFamily

/-! Refresh a single layer from an independent copy of the record.
This permits the use of one fixed observation space for the whole
grid and all its product estimates. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist MeasureTheory
variable {J Ω : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    [MeasurableSpace Ω] {ξ η μ : Measure Ω} {a b : ℝ}
    {Z : Ω → Twin k J} {B : Ω → DoubleOp (Occ k × J)}

theorem refreshed {f : Ω × Ω → Ω} (hf : MeasurePreserving f (ξ.prod η) μ)
    (he : entrywise Z) (hp : recordPrice (ξ.prod η) (Z ∘ f) b) :
    recordPrice μ Z b := by
  have hm := (measurable_schmidt he).aestronglyMeasurable (μ:=μ)
  refine ⟨he,(hf.integrable_comp hm).mp hp.2.1,?_⟩
  rw [← hf.map_eq,MeasureTheory.integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hm)]
  exact hp.2.2

variable [SFinite ξ] [SFinite η]

theorem refresh_price {f : Ω × Ω → Ω} (hf : MeasurePreserving f (ξ.prod η) μ)
    (hp : ∀ p, Z (f p) = Z p.1) (hq : ∀ p, B (f p) = B p.2)
    (hz : recordPrice ξ Z b) (ha : 0 ≤ a) (he : entrywise B)
    (h : ∀ X, recordPrice η (fun ω => applyTwin (B ω) X) (a * schmidtSum X)) :
    recordPrice μ (fun ω => applyTwin (B ω) (Z ω)) (a*b) := by
  refine refreshed hf (he.twin hz.1) ?_
  simp only [Function.comp_def,hp,hq]
  exact fresh_price hz ha he (fun _ => h _)

variable {C : Type*} [DecidableEq C] {t u : Finset C} {L : List C} {R S : C → Occ k}
    {θ : ℝ}

theorem refresh_marks {f : Ω × Ω → Ω} (hf : MeasurePreserving f (ξ.prod η) μ)
    (hp : ∀ p, Z (f p) = Z p.1) (hq : ∀ p, B (f p) = B p.2)
    (hl : L.Nodup) (ht : t ⊆ L.toFinset) (hd : Disjoint t u)
    (hz : recordPrice ξ (fun ω => applyTwin (bundle J θ S u L) (Z ω)) b)
    (ha : 0 ≤ a) (he : entrywise B)
    (h : ∀ X, recordPrice η (fun ω => applyTwin (B ω) X) (a * schmidtSum X))
    (hm : ∀ ω, ∀ c ∈ u, travels (regionG J (R c)) (regionG J (S c)) (B ω))
    (ho : ∀ ω, ∀ c ∈ t, oddOn (R c) (applyTwin (B ω) (Z ω))) :
    recordPrice μ (fun ω => applyTwin (bundle J θ R (t ∪ u) L) (applyTwin (B ω) (Z ω)))
      ((∏ c ∈ t, markFactor θ (R c)) * (a*b)) := by
  have h1 := refresh_price (B:=B) hf (fun p => by rw [hp p]) hq hz ha he h
  simp only [bundle_step θ R S L hd (hm _)]
  apply bundle_price θ R t L hl ht h1
  intro ω c hc i hi
  rw [← applyTwin_mul,← bundle_travel θ R S u L (hm ω),applyTwin_mul]
  exact bundle_stable θ R u L (ho ω c hc i hi)

end Monitoring.Bond
