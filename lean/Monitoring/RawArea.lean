import Monitoring.RawCharge
import Monitoring.RawTemporal

/-! Finite-component form of the arbitrary-input estimate.
The size of the reference system does not enter the constants. -/
noncomputable section
namespace Monitoring.Components
open Matrix Finset Frame Clip Sector Covariance
open scoped ComplexOrder Kronecker
variable {k m n : ℕ} {E : Type*} [Fintype E]

open MeasureTheory
variable {Ω C : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {b T H : ℝ}
variable {F : Type*} [Fintype F] [Inhabited F] {a z q : ℝ}
    {K : Ω → Mat (m+n)} {Y : Matrix (Occ (m+n)) E ℂ}

theorem finite_chain (hl : 0 < m+n) (hc : complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hy : probabilityWeight Y = 1) (hp : 0 < a)
    (hd : Discounts z q) (ht : 0 < T) (initial : temporal C F ξ K z q T)
    (sites : ∀ i, spatial C F ξ (fun ω => K ω * Y) z q T i) :
    (∫ ω, observed m n a (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient (min a (1/2)) *
        charge m (z^exponent (min a (1/2))) (T^exponent (min a (1/2))) +
      (prefactor (min a (1/2)) + 6) *
        ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^(min a (1/2)) := by
  letI := hc.probability hy
  exact area_of_rows hl hc hn (initial.bound hc.1 hd ht.le) ht hy hp
    (spatial.boundary_bound ht.le hd (hc.1.product (constant_entries Y)) sites
      (lt_min hp (by norm_num)))

theorem chain_bound (hl : 0 < m+n) (hc : complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hy : probabilityWeight Y = 1) (hp : 0 < a)
    (hd : Discounts z q) (ht : 0 < T) (initial : temporal C F ξ K z q T)
    (sites : ∀ i, spatial C F ξ (fun ω => K ω * Y) z q T i) (hz : z < 1) :
    (∫ ω, observed m n a (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient (min a (1/2)) *
        (z^exponent (min a (1/2)) / (1-z^exponent (min a (1/2))) +
          m * T^exponent (min a (1/2))) +
      (prefactor (min a (1/2)) + 6) *
        ((m+n:ℕ):ℝ) * (Sector.price (m+n) T)^(min a (1/2)) := by
  have hb : 0 < min a (1/2) := lt_min hp (by norm_num)
  exact (finite_chain hl hc hn hy hp hd ht initial sites).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (charge_le m (Real.rpow_nonneg hd.z0 _)
        (Real.rpow_lt_one hd.z0 hz (exponent_mem hb).1)
        (Real.rpow_nonneg ht.le _)) (coefficient_pos hb).le) le_rfl)

end Monitoring.Components
