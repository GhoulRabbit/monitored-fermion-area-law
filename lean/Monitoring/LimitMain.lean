import Monitoring.LimitGrid

/-! Discrete-to-continuous estimates from consistency on a time grid,
finite-product structure, normalization and local history bounds at
each resolution. The limiting instrument needs only measurable entries. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}

variable {B : ℕ → Ω → Mat (m+n)} {K : Ω → Mat (m+n)}
    {X : Matrix (Occ (m+n)) E ℂ} {a z q T : ℝ}
    {C F : Type*} [Fintype F] [Inhabited F]

theorem grid.pure {P : Oriented (m+n)} (h : grid ξ B K)
    (hk : entrywise K) (hb : ∀ l, complete ξ (B l)) (hw : words ξ B)
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 ≤ T)
    (sites : ∀ l i, spatial C F ξ (fun ω => B l ω * reference P) z q T i) :
    (∫ ω, observed m n a (K ω) (reference P)
      ∂bornMeasure ξ (fun ω => K ω * reference P)) ≤
        coefficient a * charge m (z^exponent a) (T^exponent a) := by
  have he (l : ℕ) := (hb l).1
  exact (h.strong.in_measure he hk).pure (h.strong.complete hb hk) he hw.normal
    hp hd ht sites

theorem grid.arbitrary (h : grid ξ B K)
    (hk : entrywise K) (hb : ∀ l, complete ξ (B l)) (hw : words ξ B)
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 < T)
    (hl : 0 < m+n) (hy : probabilityWeight X = 1)
    (initial : ∀ l, temporal C F ξ (B l) z q T)
    (sites : ∀ l i, spatial C F ξ (fun ω => B l ω * X) z q T i) :
    (∫ ω, observed m n a (K ω) X ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      coefficient (min a (1/2)) *
        charge m (z^exponent (min a (1/2))) (T^exponent (min a (1/2))) +
      (prefactor (min a (1/2)) + 6) *
        ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^(min a (1/2)) := by
  have he (l : ℕ) := (hb l).1
  exact (h.strong.in_measure he hk).arbitrary (h.strong.complete hb hk) he hw.normal
    hp hd ht hl hy initial sites


end Monitoring.Approximation
