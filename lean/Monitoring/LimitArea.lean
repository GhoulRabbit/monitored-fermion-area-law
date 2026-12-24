import Monitoring.LimitRow
import Monitoring.PureArea

/-! Area bounds transfer from local history estimates at finite
resolution to the limiting instrument. No limiting histories, agreement
between resolutions or convergence of the component matrices is assumed. -/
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

theorem converges.cut (h : converges ξ B K) (hc : complete ξ K)
    (hb : ∀ l, entrywise (B l)) (hy : probabilityWeight X = 1)
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 ≤ T)
    (sites : ∀ l i, spatial C F ξ (fun ω => B l ω * X) z q T i) :
    (∫ ω, boundary m n a (K ω * X) ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      2 * charge m (z^exponent a) (T^exponent a) := by
  letI := hc.probability hy
  exact rowEstimate.boundary_bound hd.z0 (hc.1.product (constant_entries X))
    (fun i => h.row hc.1 hb hd ht i (fun l => sites l i)) hp

theorem converges.pure {P : Oriented (m+n)} (h : converges ξ B K) (hc : complete ξ K)
    (hb : ∀ l, entrywise (B l))
    (hn : ∀ l, ∀ᵐ ω ∂ξ, rowsOf (B l ω) ∈ closure (admits chainMajorana))
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 ≤ T)
    (sites : ∀ l i, spatial C F ξ (fun ω => B l ω * reference P) z q T i) :
    (∫ ω, observed m n a (K ω) (reference P)
      ∂bornMeasure ξ (fun ω => K ω * reference P)) ≤
        coefficient a * charge m (z^exponent a) (T^exponent a) :=
  Pure.from_rows hc (h.normal hn) hp
    (h.cut hc hb (Pure.unit_reference _) hp hd ht sites)

theorem converges.arbitrary (h : converges ξ B K) (hc : complete ξ K)
    (hb : ∀ l, entrywise (B l))
    (hn : ∀ l, ∀ᵐ ω ∂ξ, rowsOf (B l ω) ∈ closure (admits chainMajorana))
    (hp : 0 < a) (hd : Discounts z q) (ht : 0 < T)
    (hl : 0 < m+n) (hy : probabilityWeight X = 1)
    (initial : ∀ l, temporal C F ξ (B l) z q T)
    (sites : ∀ l i, spatial C F ξ (fun ω => B l ω * X) z q T i) :
    (∫ ω, observed m n a (K ω) X ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      coefficient (min a (1/2)) *
        charge m (z^exponent (min a (1/2))) (T^exponent (min a (1/2))) +
      (prefactor (min a (1/2)) + 6) *
        ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^(min a (1/2)) :=
  area_of_rows hl hc (h.normal hn)
    (h.leg hc.1 ht.le (fun l => (initial l).bound (hb l) hd ht.le)) ht hy hp
    (h.cut hc hb hy (lt_min hp (by norm_num)) hd ht.le sites)

end Monitoring.Approximation
