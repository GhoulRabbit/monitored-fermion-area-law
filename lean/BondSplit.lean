import BondExponent
import TwistBond

/-! A split word records only its deterministic action and its summed
noise variance. The grid resolution, site factors, and clock placement
do not occur in the final bound. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist
variable {D I : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]

inductive Split (l : List I) :
    {Ω : Type} → [MeasurableSpace Ω] → Measure Ω →
      ((I → ℂ) → Ω → Operator D) → ℝ → ℝ → Prop
  | fixed {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {F : Ω → Operator D}
      (hF : vectorBound ξ F 1) :
      Split l ξ (fun _ => F) 0 0
  | drive {A : Operator D} {dt a : ℝ} {e : I} (ha : A.IsHermitian)
      (hc : normCap A a) (ht : 0 ≤ dt) (he : e ∈ l) :
      Split l white (driven A dt e) (dt*a) 0
  | kick {A : Operator D} {dt a : ℝ} {e : I} (ha : A.IsHermitian)
      (hc : normCap A a) (ht : 0 ≤ dt) (he : e ∈ l) :
      Split l white (shaken A dt e) 0 (dt*a^2)
  | fresh {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
      {K : (I → ℂ) → Ω → Operator D} {L : (I → ℂ) → Λ → Operator D}
      {a b p q : ℝ}
      (hk : Split l ξ K a b) (hl : Split l η L p q) :
      Split l (ξ.prod η) (fun z xy => L z xy.2 * K z xy.1) (a+p) (b+q)
  | pull {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} {K : (I → ℂ) → Ω → Operator D} {a b : ℝ}
      {f : Λ → Ω} (hk : Split l ξ K a b) (hf : MeasurePreserving f η ξ) :
      Split l η (fun z x => K z (f x)) a b

variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω}
    {l : List I} {a b R h ν τ : ℝ} {K : (I → ℂ) → Ω → Operator D}

theorem Split.analytic (p : Split l ξ K a b) (R : ℝ) :
    AnalyticBlock ξ l R K (2*R*a + 2*R^2*b) := by
  induction p with
  | fixed hf =>
    simpa only [mul_zero,add_zero] using AnalyticBlock.fixed (l:=l) (R:=R) hf
  | drive ha hc ht he =>
    exact (driven_block (R:=R) ha hc ht he).relax (by apply le_of_eq; ring)
  | kick ha hc ht he =>
    exact (shaken_block (R:=R) ha hc ht he).relax (by apply le_of_eq; ring)
  | fresh _ _ ih il => exact (ih.fresh il).relax (by apply le_of_eq; ring)
  | pull _ hf ih => exact ih.pull hf

def budget (ξ : Measure Ω) (l : List I) (K : (I → ℂ) → Ω → Operator D)
    (h ν τ : ℝ) : Prop :=
  ∃ a b, Split l ξ K a b ∧ a ≤ l.length * τ * h ∧ b ≤ l.length * τ * ν

theorem budget.total (p : budget ξ l K h ν τ) (hr : 0 ≤ R) :
    AnalyticBlock ξ l R K (l.length * ((2*R*h + 2*R^2*ν)*τ)) := by
  obtain ⟨a,b,hp,ha,hb⟩ := p
  apply (hp.analytic R).relax
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*R))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*R^2))).trans_eq ?_
  ring

variable {k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {B : (I → ℂ) → Ω → Mat k}

theorem budget.price [SFinite ξ] (p : budget ξ l B h ν τ) (hr : 1 < R)
    (hl : l.Nodup) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (mixed l (bondPair J B) 0 ω) X)
      (Monitoring.price R h ν τ ^ l.length * schmidtSum X) := by
  have hi := p.total (by linarith : 0 ≤ R)
  refine bond_price hr hl hi.regular ?_ X
  intro y hy _
  rw [← Real.exp_nat_mul]
  exact hi.cost y (fun i h => (hy i h).le)

end Monitoring.Bond