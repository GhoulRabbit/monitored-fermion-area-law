import TwistEntropy
import RawCharge

/-! All positive Rényi orders and the von Neumann entropy on
arbitrary inputs with finite reference. The transient is linear in
the number of sites, with a dimension-independent decay rate. -/
noncomputable section
namespace Monitoring.Twist.Expansion
open Components
open Matrix Finset Frame Clip Sector MeasureTheory Real Covariance

variable {m n M : ℕ} {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] [Inhabited F] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {l : List (Fin (m+n))} {u a b α T z q : ℝ}
    (E : Expansion C H J K l) (D : Columns (m+n) M B F E.L.toFinset)

theorem chain {Y : Matrix (Occ (m+n)) J ℂ} {C' F' : Type*} [Fintype F'] [Inhabited F']
    (hc : Sector.complete ξ K)
    (hn : ∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana))
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (prices : ∀ θ : ℝ, |θ| = M*u/4 → E.prices D ξ θ a b)
    (hd : Discounts z q) (ht : 0 ≤ T) (hz : z < 1)
    (sites : ∀ i, spatial C' F' ξ (fun ω => K ω * Y) z q T i) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*u/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * (z^exponent β / (1-z^exponent β) + m * T^exponent β) +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  letI := hc.probability hy
  have hβ : 0 < min α (1/2) := lt_min hp (by norm_num)
  exact (E.entropy D hc hn hy hp hl hall hu ha hb prices
    (spatial.boundary_bound ht hd (hc.1.product (constant_entries Y)) sites hβ)).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (charge_le m (Real.rpow_nonneg hd.z0 _)
        (Real.rpow_lt_one hd.z0 hz (exponent_mem hβ).1)
        (Real.rpow_nonneg ht _)) (coefficient_pos hβ).le) le_rfl)

end Monitoring.Twist.Expansion