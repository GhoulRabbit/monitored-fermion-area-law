import BondMultiFlow

/-! One Cauchy formula covers every active component at once.
Only real ternary switch values enter the final expression. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}

theorem marked_congr {D : Type*} (s : Finset I) (l : List I)
    {B C : (I → ℂ) → Ω → Operator D} (he : ∀ y ∈ switches l, B y = C y) :
    byParity s l B 0 = byParity s l C 0 := by
  induction l generalizing B C with
  | nil => exact he 0 (by simp [switches])
  | cons i l ih =>
    rw [byParity,byParity]
    apply ih
    intro y hy
    have h0 := he _ (switches_update hy i (z:=0) (by simp))
    have h1 := he _ (switches_update hy i (z:=1) (by simp))
    have hn := he _ (switches_update hy i (z:=-1) (by simp))
    funext ω
    simp only [markedEdge,parityBond,h0,h1,hn]

theorem clamp_eq (hd : Disjoint F T) {y : I → ℂ} (hy : y ∈ switches F.toList) :
    clamp F T y = exterior T y := by
  funext i
  by_cases hi : i ∈ F
  · simp [clamp,exterior,hi,disjoint_left.mp hd hi]
  have he : y i = 0 :=
    Classical.byContradiction fun hn => hi (mem_toList.mp (switch_support hy hn))
  simp [clamp,activate,exterior,hi,he]

variable [MeasurableSpace Ω] {ξ : Measure Ω} [SFinite ξ] {x h ν a : ℝ}

theorem Flow.signed (hf : Flow J ξ F (reduced x) S K c p)
    (hr : 1 < reduced x) (hc : c ≤ F.card * expense x h ν a)
    (hp : S.card * (a*(1/(2*a))) ≤ p) (s : Finset I) (b : Bool)
    (X : Twin k J) (hx : oddOn S X) :
    recordPrice ξ (byParity s F.toList (fun y ω => actAt b K y ω X) 0)
      (multiCharge F s S x h ν a * schmidtSum X) := by
  have hreg : regular ξ (reduced x) F.toList (fun y ω => actAt b K y ω X) := by
    cases b
    · have ht := regular_twin (regular_pair (J:=J) hf.analytic.regular) X
      simp only [bondPair,pairOp,applyTwin_kron] at ht
      exact ht
    exact hf.analytic.instrument X
  have ha := parity_mixed s F.toList 0 hr (nodup_toList _) hreg
    (fun y hy _ => hf.cost b y hy X hx)
  rw [combined_charge,mul_assoc]
  simp only [toList_toFinset] at ha ⊢
  exact ⟨ha.1,ha.2.1,ha.2.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub hc hp))
      (schmidt_nonneg _)) (profile_nonneg _ _ hr))⟩

theorem Flow.twin (hf : Flow J ξ F (reduced x) S (fun z => K (clamp F T z)) c p)
    (hd : Disjoint F T) (hr : 1 < reduced x) (hc : c ≤ F.card * expense x h ν a)
    (hp : S.card * (a*(1/(2*a))) ≤ p) (s : Finset I)
    (X : Twin k J) (hx : oddOn S X) :
    recordPrice ξ (fun ω => applyTwin
      (byParity s F.toList (fun z => bondPair J K (exterior T z)) 0 ω) X)
      (multiCharge F s S x h ν a * schmidtSum X) := by
  rw [parity_twin]
  have hn := hf.signed hr hc hp s false X hx
  have he : byParity s F.toList (fun z ω => actAt false (fun w => K (clamp F T w)) z ω X) 0 =
      byParity s F.toList (fun z ω => applyTwin (bondPair J K (exterior T z) ω) X) 0 := by
    apply marked_congr
    intro y hy
    funext ω
    simp only [actAt,secondLeg,Bool.false_eq_true,if_false,clamp_eq hd hy,
      bondPair,pairOp,applyTwin_kron]
    rfl
  rw [he] at hn
  exact hn

theorem Flow.single (hf : Flow J ξ F (reduced x) S (fun z => K (clamp F T z)) c p)
    (hd : Disjoint F T) (hr : 1 < reduced x) (hc : c ≤ F.card * expense x h ν a)
    (hp : S.card * (a*(1/(2*a))) ≤ p) (s : Finset I)
    (X : Twin k J) (hx : oddOn S X) :
    recordPrice ξ (byParity s F.toList (extension (fun z => K (exterior T z)) X) 0)
      (multiCharge F s S x h ν a * schmidtSum X) := by
  have hn := hf.signed hr hc hp s true X hx
  have he : byParity s F.toList (fun z ω => actAt true (fun w => K (clamp F T w)) z ω X) 0 =
      byParity s F.toList (extension (fun z => K (exterior T z)) X) 0 := by
    apply marked_congr
    intro y hy
    funext ω
    simp only [actAt,secondLeg,if_true,extension,mirror_switches hy,clamp_eq hd hy]
  rw [he] at hn
  exact hn

end Monitoring.Bond