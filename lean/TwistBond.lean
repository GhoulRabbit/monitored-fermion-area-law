import BondMixed
import TwistOutside

/-! Finite differences commute with the twin action. The analytic
hypothesis is imposed on the one-copy propagator. Both copies use
the same complex parameter and the same measurement record. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory Frame Clip Sector Bond Function Metric
open scoped Kronecker
variable {D I Ω : Type*} [Fintype D] [DecidableEq I]
  {F : (I → ℂ) → Ω → DoubleOp D} {x : I → ℂ}

theorem mixed_twin (l : List I) (X : Operator D) :
    (fun ω => applyTwin (mixed l F x ω) X) =
      mixed l (fun y ω => applyTwin (F y ω) X) x := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [mixed, mixed, ih]
    simp only [edge, applyTwin_sub]
    rfl

variable [MeasurableSpace Ω] {ξ : Measure Ω} {ρ : ℝ} {l : List I}

theorem regular_twin (h : regular ξ ρ l F) (X : Operator D) :
    regular ξ ρ l (fun y ω => applyTwin (F y ω) X) := by
  intro i hi y
  obtain ⟨hm, hd⟩ := h i hi y
  refine ⟨hm.twin (constant_entries X), ?_⟩
  filter_upwards [hd] with ω hw
  intro a b
  simp only [applyTwin, of_apply, mulVec, dotProduct]
  exact DifferentiableOn.sum fun j _ => (hw (a,b) j).mul_const _

variable {k : ℕ} {K : (I → ℂ) → Ω → Mat k} {J : Type*} [DecidableEq J]

def bondPair (J : Type*) [DecidableEq J] (K : (I → ℂ) → Ω → Mat k)
    (x : I → ℂ) (ω : Ω) := pairOp J (K x ω)

theorem regular_pair (h : regular ξ ρ l K) : regular ξ ρ l (bondPair J K) := by
  intro i hi y
  obtain ⟨hm,hd⟩ := h i hi y
  constructor
  · intro a b
    simp only [bondPair,pairOp,onFirst,kronecker_apply]
    exact ((hm _ _).mul measurable_const).mul ((hm _ _).mul measurable_const)
  filter_upwards [hd] with ω hw
  intro a b
  simp only [bondPair,pairOp,onFirst,kronecker_apply]
  exact ((hw _ _).mul_const _).mul ((hw _ _).mul_const _)

variable [Fintype J] [SFinite ξ] {h ν τ : ℝ}

theorem bond_price (hρ : 1 < ρ) (hl : l.Nodup) (hr : regular ξ ρ l K)
    (hb : ∀ y : I → ℂ, (∀ i ∈ l, ‖y i‖ = ρ) → (∀ i ∉ l, y i = x i) →
      vectorBound ξ (K y) (Real.exp ((2*ρ*h+2*ρ^2*ν)*τ) ^ l.length))
    (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (mixed l (bondPair J K) x ω) X)
      (Monitoring.price ρ h ν τ ^ l.length * schmidtSum X) := by
  rw [mixed_twin, Monitoring.price, div_pow, div_mul_eq_mul_div]
  apply mixed_price l x hρ hl (regular_twin (regular_pair hr) X)
  intro y hy he
  have hv := (hb y hy he).spectator (J:=J)
  refine ⟨?_,?_⟩
  · simp only [bondPair,pairOp,applyTwin_kron]
    exact (hv.1.product (constant_entries X)).product hv.1.transpose
  · exact instrument_twin hv X

end Monitoring.Twist
