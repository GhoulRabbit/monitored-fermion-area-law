import BondRefinement
import TwistRate

/-! One limit instrument for all inputs and all entropy orders.
The two hypotheses on the refinement sequence involve pairs of
finite resolutions and the finite instruments at each resolution. -/
noncomputable section
namespace Monitoring.Approximation
open Components Twist Matrix Finset Frame Clip Sector MeasureTheory Real Covariance

variable {m n M : ℕ} {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] [Inhabited F] {ξ : Measure Ω}
    {l : List (Fin (m+n))} {a t : ℝ}
    {Z : ℕ → Ω → Mat (m+n)}

theorem Refinement.entropy {C' F' : Type*} [Fintype F'] [Inhabited F']
    (h : Refinement ξ Z) (hc : ∀ j, Sector.complete ξ (Z j)) (hw : words ξ Z)
    (E : ∀ j, Twist.Expansion C H J (Z j) l) (D : ∀ j, Columns (m+n) M B F (E j).L.toFinset)
    (hl : l.Nodup) (hall : l.toFinset = univ)
    (layers : ∀ j, (E j).layers (D j) ξ signedScale signedScale)
    (sites : ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
      ∀ j i, spatial C' F' ξ (fun ω => Z j ω * Y) signedDiscount signedDiscount (signedDiscount^M) i) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ Z K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ (a t α : ℝ), 2*a*t ≤ (M:ℝ)+1 → 0 < α →
      ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          cutConstant β + timeConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t) := by
  obtain ⟨K,hk,hs⟩ := h.limit hc
  have hz := fun j => (hc j).1
  have hm := hs.in_measure hz hk.1
  refine ⟨K,hk,hs,hm.normal hw.normal,?_⟩
  intro a t α ht hp Y hy
  have hd : Discounts signedDiscount signedDiscount := by
    constructor <;> norm_num [signedDiscount]
  exact (hm.marked hk hz hw.normal E D hy hp hl hall signedScale_pos.le le_rfl le_rfl
    (fun j θ _ => (E j).of_layers (D j) (hc j) (layers j) θ)
    hd (pow_nonneg hd.q0 M) (by norm_num [signedDiscount]) (sites Y hy)).trans
    (elapsed_bound (lt_min hp (by norm_num)) (min_le_right _ _) ht)

end Monitoring.Approximation