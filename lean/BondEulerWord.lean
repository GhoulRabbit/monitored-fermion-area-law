import BondMixedAnalytic
import BondUniform

/-! An analytic finite approximation with both diagonal and hopping
noise on the same edge. Cost accounting separates deterministic norm
from noise variance. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Frame Clip Sector Approximation
variable {D I : Type*} [Fintype D] [DecidableEq D] [DecidableEq I]

inductive EulerWord (l : List I) (R : ℝ) :
    {Ω : Type} → [MeasurableSpace Ω] → Measure Ω →
      ((I → ℂ) → Ω → Operator D) → ℝ → ℝ → Prop
  | fixed {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {F : Ω → Operator D}
      (hF : vectorBound ξ F 1) : EulerWord l R ξ (fun _ => F) 0 0
  | drive {A : Operator D} {dt a : ℝ} {e : I} (ha : A.IsHermitian)
      (hc : normCap A a) (ht : 0 ≤ dt) (he : e ∈ l) :
      EulerWord l R white (driven A dt e) (dt*a) 0
  | mixed {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
      {W : Ω → ℝ} {N A : Operator D} {dt b : ℝ} {e : I}
      (hw : Innovation ξ W dt) (ht : 0 ≤ dt) (hd : Nᴴ = N) (ha : Aᴴ = A)
      (hp : normCap (N+A) b) (hm : normCap (N-A) b) (he : e ∈ l) :
      EulerWord l R ξ (fun y => dampedGate N A R b dt W (y e)) 0 (dt*b^2)
  | fresh {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
      {K : (I → ℂ) → Ω → Operator D} {L : (I → ℂ) → Λ → Operator D}
      {a b p q : ℝ}
      (hk : EulerWord l R ξ K a b) (hl : EulerWord l R η L p q) :
      EulerWord l R (ξ.prod η) (fun z xy => L z xy.2 * K z xy.1) (a+p) (b+q)
  | pull {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} {K : (I → ℂ) → Ω → Operator D} {a b : ℝ}
      {f : Λ → Ω} (hk : EulerWord l R ξ K a b) (hf : MeasurePreserving f η ξ) :
      EulerWord l R η (fun z x => K z (f x)) a b

variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω}
    {l : List I} {a b R h ν τ : ℝ} {K : (I → ℂ) → Ω → Operator D}

theorem EulerWord.analytic (p : EulerWord l R ξ K a b) (hr : 1 ≤ R) :
    AnalyticBlock ξ l R K (2*R*a + 2*(R^2+1/4)*b) := by
  induction p with
  | fixed hf =>
    simpa only [mul_zero,add_zero] using AnalyticBlock.fixed (l:=l) (R:=R) hf
  | drive ha hc ht he =>
    exact (driven_block (R:=R) ha hc ht he).relax (by apply le_of_eq; ring)
  | mixed hw ht hd ha hp hm he =>
    exact (hw.mixed_block ht hr hd ha hp hm he).relax (by apply le_of_eq; ring)
  | fresh _ _ ih il => exact (ih.fresh il).relax (by apply le_of_eq; ring)
  | pull _ hf ih => exact ih.pull hf

def fullRate (l : List I) (R h ν τ : ℝ) :=
  l.length * ((2*R*h + 2*(R^2+1/4)*ν)*τ)

theorem EulerWord.total (p : EulerWord l R ξ K a b) (hr : 1 ≤ R)
    (ha : a ≤ l.length * τ * h) (hb : b ≤ l.length * τ * ν) :
    AnalyticBlock ξ l R K (fullRate l R h ν τ) := by
  apply (p.analytic hr).relax
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 2*R))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(R^2+1/4)))).trans_eq ?_
  unfold fullRate
  ring

variable {k : ℕ} {B : ℕ → (I → ℂ) → Ω → Mat k} {U : (I → ℂ) → Ω → Mat k}

theorem uniform_of_euler (hr : 1 ≤ R)
    (hw : ∀ n, ∃ a b, EulerWord l R ξ (B n) a b ∧
       a ≤ l.length * τ * h ∧ b ≤ l.length * τ * ν)
    (hc : ∀ y ∈ switches l, converges ξ (fun n => B n y) (U y)) :
    UniformApprox ξ l U R (fullRate l R h ν τ) := by
  refine ⟨B,?_,hc⟩
  intro n
  obtain ⟨_,_,hw',ha,hb⟩ := hw n
  exact hw'.total hr ha hb

end Monitoring.Bond