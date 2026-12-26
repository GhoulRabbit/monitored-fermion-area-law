import BondMultiProgram
import BondMultiFace

/-! A common finite-grid expression for the two actions. Its
dependence on a clock schedule will be handled by equality
almost everywhere with a circuit using that schedule. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier
open scoped Classical
variable {k n : ℕ} {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {η : ℕ → Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {x h ν a : ℝ} {F T : Finset I} {S : Occ k}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}
variable {ℓ : ℝ} {H : Occ k}

def evaluate (F T s : Finset I) (b : Bool) (K : (I → ℂ) → Ω → Mat k) (X : Twin k J) :=
  byParity s F.toList (fun y ω => actAt b (fun z => K (clamp F T z)) y ω X) 0

theorem evaluate_entries (F T s : Finset I) (b : Bool) (he : ∀ y, entrywise (K y))
    (X : Twin k J) : entrywise (evaluate F T s b K X) := by
  refine parity_entries s (fun y _ => ?_)
  exact ((amp_entries (J:=J) (he _)).product (constant_entries X)).product
    (leg_entries (J:=J) b y (K:=fun z => K (clamp F T z)) (fun _ => he _))

omit [MeasurableSpace Ω] in
theorem evaluate_point {L : (I → ℂ) → Ω → Mat k} {ω : Ω} (he : ∀ z, K z ω = L z ω)
    (F T s : Finset I) (b : Bool) (X : Twin k J) :
    evaluate F T s b K X ω = evaluate F T s b L X ω := by
  suffices ∀ (l : List I) (B C : (I → ℂ) → Ω → Operator (Occ k × J)),
      (∀ z, B z ω = C z ω) → byParity s l B 0 ω = byParity s l C 0 ω by
    apply this
    intro z
    simp only [actAt,secondLeg,he]
  intro l
  induction l with
  | nil => exact fun _ _ h => h 0
  | cons i l ih =>
    intro B C h
    rw [byParity,byParity]
    exact ih _ _ (fun _ => by simp only [markedEdge,parityBond,h])

omit [MeasurableSpace Ω] in
theorem evaluate_twin (hd : Disjoint F T) (s : Finset I) (X : Twin k J) :
    evaluate F T s false K X = (fun ω => applyTwin
      (byParity s F.toList (fun z => bondPair J K (exterior T z)) 0 ω) X) := by
  rw [parity_twin]
  apply marked_congr
  intro y hy
  funext ω
  simp only [actAt,secondLeg,Bool.false_eq_true,if_false,clamp_eq hd hy,
    bondPair,pairOp,applyTwin_kron]
  rfl

omit [MeasurableSpace Ω] in
theorem evaluate_single (hd : Disjoint F T) (s : Finset I) (X : Twin k J) :
    evaluate F T s true K X =
      byParity s F.toList (extension (fun z => K (exterior T z)) X) 0 := by
  apply marked_congr
  intro y hy
  funext ω
  simp only [actAt,secondLeg,if_true,extension,mirror_switches hy,clamp_eq hd hy]

theorem Flow.evaluate [SFinite ξ] {c p R : ℝ}
    (hf : Flow J ξ F R S (fun z => K (clamp F T z)) c p)
    (hr : 1 < R) (s : Finset I) (b : Bool) (X : Twin k J) (hx : oddOn S X) :
    recordPrice ξ (Bond.evaluate F T s b K X)
      (profile s F R * Real.exp (c-p) * schmidtSum X) := by
  have hreg : regular ξ R F.toList
      (fun y ω => actAt b (fun z => K (clamp F T z)) y ω X) := by
    cases b
    · have ht := regular_twin (regular_pair (J:=J) hf.analytic.regular) X
      simp only [bondPair,pairOp,applyTwin_kron] at ht
      exact ht
    exact hf.analytic.instrument X
  have ha := parity_mixed s F.toList 0 hr (nodup_toList _) hreg
    (fun y hy _ => hf.cost b y hy X hx)
  simpa only [toList_toFinset,mul_assoc,Bond.evaluate] using ha

end Monitoring.Bond