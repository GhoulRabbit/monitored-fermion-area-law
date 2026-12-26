import TwistGraphRows
import TwistRefinement

/-! The full shell estimate for arbitrary inputs is valid before
specializing the metric, ambient dimension or Rényi order. -/
noncomputable section
namespace Monitoring.Approximation
open Components Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real Covariance

variable {m n M : ℕ} {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] [Inhabited F] {ξ : Measure Ω}
    {K : Ω → Mat (m+n)} {l : List (Fin (m+n))} {u a b α T G : ℝ} {d : ℕ → ℝ}
    {Z : ℕ → Ω → Mat (m+n)}

theorem converges.graph {Y : Matrix (Occ (m+n)) J ℂ}
    (h : converges ξ Z K) (hc : Sector.complete ξ K) (hz' : ∀ j, Sector.complete ξ (Z j))
    (hn : ∀ j, ∀ᵐ ω ∂ξ, rowsOf (Z j ω) ∈ closure (admits chainMajorana))
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (prices : ∀ j, ∀ θ : ℝ, |θ| = M*u/4 → (E j).prices (D j) ξ θ a b)
    (hd : ∀ i ∈ range m, 0 ≤ d i ∧ d i ≤ 1) (ht : 0 ≤ T)
    (sites : ∀ j, chargedRows ξ (fun ω => Z j ω * Y) d T G) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*u/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * graphBound (range m) (exponent β) T G d +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  have hβ : 0 < min α (1/2) := lt_min hp (by norm_num)
  have costs (θ : ℝ) (ht' : |θ| = M*u/4) :=
    h.real_cost hc.1 (fun j => (hz' j).1) (exp_pos _).le
      (fun j => (E j).cost (D j) hl hu ha hb ht' (prices j _ ht'))
  exact entropy_of_costs hc (h.normal hn) hy hp hl hall hu costs
    (h.graph_rows hc.1 hz' hy hd ht hβ sites)

theorem grid.graph {Y : Matrix (Occ (m+n)) J ℂ}
    (h : grid ξ Z K) (hk : entrywise K) (hc : ∀ j, Sector.complete ξ (Z j))
    (hw : words ξ Z)
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hy : probabilityWeight Y = 1) (hp : 0 < α)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (layers : ∀ j, (E j).layers (D j) ξ signedScale signedScale)
    (hd' : ∀ i ∈ range m, 0 ≤ d i ∧ d i ≤ 1)
    (sites : ∀ j, chargedRows ξ (fun ω => Z j ω * Y) d (signedDiscount^M) G) :
    let β := min α (1/2)
    let r := exp (-(M:ℝ)*signedScale/6)
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
      coefficient β * graphBound (range m) (exponent β) (signedDiscount^M) G d +
      ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  have hd : Discounts signedDiscount signedDiscount := by
    constructor <;> norm_num [signedDiscount]
  have hz' := fun j => (hc j).1
  exact (h.strong.in_measure hz' hk).graph (h.strong.complete hc hk) hc hw.normal
    E D hy hp hl hall signedScale_pos.le le_rfl le_rfl
    (fun j θ _ => (E j).of_layers (D j) (hc j) (layers j) θ)
    hd' (pow_nonneg hd.q0 M) sites

end Monitoring.Approximation