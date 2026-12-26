import TwistCross

/-! Fresh observations in successive layers. The two copies share the
observation within a layer. Earlier marks preserve the lower odd sites
needed by a singleton, and new marks are charged at this interface. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory
variable {k : ℕ} {Ω Λ J C : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
    [DecidableEq J] [Fintype J] [DecidableEq C] {a b : ℝ}
    {Z : Ω → Twin k J} {A : Λ → DoubleOp (Occ k × J)}

def oddOn (D : Occ k) (X : Twin k J) := ∀ j ∈ D, oddAt j X

theorem fresh_price (hZ : recordPrice ξ Z b) (ha : 0 ≤ a) (hA : entrywise A)
    (h : ∀ ω, recordPrice η (fun y => applyTwin (A y) (Z ω)) (a * schmidtSum (Z ω))) :
    recordPrice (ξ.prod η) (fun p => applyTwin (A p.2) (Z p.1)) (a * b) :=
  hZ.step ha ((hA.precompose measurable_snd).twin (hZ.1.precompose measurable_fst)) h

theorem bundle_next (θ : ℝ) (R S : C → Occ k) {t u : Finset C} (L : List C)
    (hl : L.Nodup) (ht : t ⊆ L.toFinset) (hd : Disjoint t u) (D : Occ k)
    (hZ : recordPrice ξ (fun ω => applyTwin (bundle J θ S u L) (Z ω)) b)
    (hD : ∀ ω, oddOn D (Z ω))
    (ha : 0 ≤ a) (hA : entrywise A)
    (h : ∀ X : Twin k J, oddOn D X →
      recordPrice η (fun y => applyTwin (A y) X) (a * schmidtSum X))
    (he : ∀ y, ∀ c ∈ u, travels (regionG J (R c)) (regionG J (S c)) (A y))
    (ho : ∀ ω y, ∀ c ∈ t, oddOn (R c) (applyTwin (A y) (Z ω))) :
    recordPrice (ξ.prod η) (fun p => applyTwin (bundle J θ R (t ∪ u) L)
        (applyTwin (A p.2) (Z p.1)))
      ((∏ c ∈ t, markFactor θ (R c)) * (a*b)) := by
  have hp := fresh_price hZ ha hA (fun ω => h _
    (fun _ hj => bundle_stable θ S u L (hD ω _ hj)))
  simp only [bundle_step θ R S L hd (he _)]
  apply bundle_price θ R t L hl ht hp
  intro p c hc i hi
  rw [← applyTwin_mul,← bundle_travel θ R S u L (he p.2),applyTwin_mul]
  exact bundle_stable θ R u L (ho _ _ c hc i hi)

end Monitoring.Twist
