import TwistSchedule

/-! Pass from unmarked grouped records with their actual layer costs
to both Born bounds. Each component may use its own thinnest cut. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory Real Frame Clip Sector
variable {k M : ℕ} {Ω C H J B F : Type*} [DecidableEq C] [DecidableEq J] [Fintype J]
  [Fintype F] {K : Ω → Mat k} {l : List (Fin k)}

namespace Columns
variable {s : Finset C} (D : Columns k M B F s)

def thinnest (c : C) := (D.visit c).odd (D.visit c).narrow

def unmarked (a b : ℝ) (c : C) := D.P c *
  (exp (-a)^(D.visit c).horizontal * exp (-b)^(D.visit c).vertical)

omit [DecidableEq C] in
theorem split_price (θ a b : ℝ) (t : Finset C) :
    (∏ c ∈ t, D.price θ a b c) =
      (∏ c ∈ t, markFactor θ (D.thinnest c)) * ∏ c ∈ t, D.unmarked a b c := by
  simp only [price,Visits.factor,thinnest,unmarked,prod_mul_distrib]

end Columns

namespace Expansion
variable (E : Expansion C H J K l) (D : Columns k M B F E.L.toFinset)

def exterior (Z : Twin k J) (t : Finset C) (ω : Ω) : Twin k J :=
  applyTwin (∑ h ∈ E.S with t ⊆ E.p h, sector J (E.s h) * E.U h ω) Z

theorem mark_exterior (Z : Twin k J) (t : Finset C) (θ : ℝ) :
    groupedVector E.R E.L E.S E.p E.s θ E.U Z t =
      fun ω => applyTwin (bundle J θ E.R t E.L) (E.exterior Z t ω) := by
  funext ω
  rw [groupedVector,applyTwin_mul]
  rfl

variable [MeasurableSpace Ω] {ξ : Measure Ω} {a b u : ℝ}

def layers (ξ : Measure Ω) (a b : ℝ) : Prop :=
  ∀ X Y : Matrix (Occ k) J ℂ, probabilityWeight X = 1 → probabilityWeight Y = 1 →
    ∀ t ∈ supported E.L E.S E.p, t.Nonempty →
      Schedule J E.L D.thinnest ξ (E.exterior (join X Y) t) E.R t
        (∏ c ∈ t, D.unmarked a b c)

theorem of_layers (hk : Sector.complete ξ K) (h : E.layers D ξ a b) (θ : ℝ) :
    E.prices D ξ θ a b := by
  refine E.prices_nonempty D hk ?_
  intro X Y hx hy t ht hn
  rw [E.mark_exterior,D.split_price]
  exact (h X Y hx hy t ht hn).estimate E.hL θ

variable [Inhabited F]

theorem layer_bounds {s : Ω → ℝ} {t : Ω → Data k} {X : Matrix (Occ k) J ℂ}
    (hk : Sector.complete ξ K) (hm : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hx : probabilityWeight X = 1) (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b) (h : E.layers D ξ a b) :
    let r := exp (-(M:ℝ)*u/6)
    let P := bornMeasure ξ (fun ω => K ω * X)
    (∫ ω, gen (t ω).1 (K ω * X) r⁻¹ ∂P) ≤ exp (6*k*r) ∧
    (∫ ω, excitations (t ω).1 (K ω * X) ∂P) ≤ 9*k*r :=
  E.bounds D hk hm eq hx hl hall hu ha hb (fun θ _ => E.of_layers D hk h θ)

end Expansion
end Monitoring.Twist
