import BondParityMixed
import BondSingle

/-! Profile prices for physical products. For the one-copy instrument
the second factor uses the mirror parameter. For the two-copy map
both factors use the same holomorphic parameter. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist
variable {D I Ω : Type*} [Fintype D] [DecidableEq I]
  {F : (I → ℂ) → Ω → DoubleOp D} {x : I → ℂ}

theorem parity_twin (s : Finset I) (l : List I) (X : Operator D) :
    (fun ω => applyTwin (byParity s l F x ω) X) =
      byParity s l (fun y ω => applyTwin (F y ω) X) x := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [byParity,byParity,ih]
    simp only [markedEdge,parityBond,applyTwin_smul,applyTwin_add,applyTwin_sub]
    rfl

def parityCost (s : Finset I) (l : List I) (R h ν τ : ℝ) :=
  profile s l.toFinset R * Real.exp ((2*R*h+2*R^2*ν)*τ)^l.length

variable {l : List I} {R h ν τ : ℝ} {k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Ω₀ : Type} [MeasurableSpace Ω₀] {ξ : Measure Ω₀} [SFinite ξ]
    {B : (I → ℂ) → Ω₀ → Mat k}

theorem budget.by_twin (p : budget ξ l B h ν τ) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (byParity s l (bondPair J B) 0 ω) X)
      (parityCost s l R h ν τ * schmidtSum X) := by
  have hi := p.total (by linarith : 0 ≤ R)
  rw [parity_twin,parityCost,mul_assoc,← Real.exp_nat_mul]
  apply parity_mixed s l 0 hr hl (regular_twin (regular_pair hi.regular) X)
  intro y hy _
  have hv := (hi.cost y (fun i h => (hy i h).le)).spectator (J:=J)
  refine ⟨?_,?_⟩
  · simp only [bondPair,pairOp,applyTwin_kron]
    exact (hv.1.product (constant_entries X)).product hv.1.transpose
  · exact instrument_twin hv X

theorem budget.by_single (p : budget ξ l B h ν τ) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup) (X : Operator (Occ k × J)) :
    recordPrice ξ (byParity s l (extension B X) 0)
      (parityCost s l R h ν τ * schmidtSum X) := by
  have hi := p.total (by linarith : 0 ≤ R)
  rw [parityCost,mul_assoc,← Real.exp_nat_mul]
  apply parity_mixed s l 0 hr hl (hi.instrument X)
  exact fun y hy _ => hi.physical y hy X

end Monitoring.Bond