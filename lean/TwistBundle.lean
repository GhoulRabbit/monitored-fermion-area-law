import TwistCharge
import TwistEmpty

/-! Several components can use one interface. Only the odd sites they
use need to be fixed. Unmarked exterior labels can remain summed. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory
open scoped symmDiff
variable {k : ℕ} {J C : Type*} {X : Twin k J} {j : Fin k}

theorem boost_stable (θ : ℝ) (l : List (Fin k)) (h : oddAt j X) :
    oddAt j (boost θ l X) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro a b hn
    by_contra hj
    have h₁ := not_not.mp (mt (ih a b) hj)
    have h₂ := not_not.mp (mt (ih (flipCopy {i} a) (flipCopy {i} b))
      (by simpa only [flipCopy,Equiv.coe_fn_mk,xor_both] using hj))
    simp [boost,boostSite,hyperbolicGate,pairFlip,h₁,h₂] at hn

variable [DecidableEq J] [Fintype J]

theorem mark_stable (θ : ℝ) (R : Occ k) (h : oddAt j X) :
    oddAt j (applyTwin (markedOp θ (regionG J R)) X) := by
  have e := flow_real θ R.toList R.nodup_toList X
  rw [toList_toFinset] at e
  rw [markedOp,applyTwin_sub,applyTwin_one,e]
  intro a b hn
  by_contra hj
  have h₁ := not_not.mp (mt (h a b) hj)
  have h₂ := not_not.mp (mt (boost_stable θ R.toList h a b) hj)
  simp [h₁,h₂] at hn

variable [DecidableEq C]

def bundle (J : Type*) [Fintype J] [DecidableEq J] (θ : ℝ)
    (R : C → Occ k) (t : Finset C) (L : List C) : DoubleOp (Occ k × J) :=
  chosenProduct (fun i => markedOp θ (regionG J (R i))) t L

theorem bundle_stable (θ : ℝ) (R : C → Occ k) (t : Finset C) (L : List C)
    (h : oddAt j X) : oddAt j (applyTwin (bundle J θ R t L) X) := by
  unfold bundle
  induction L with
  | nil => rwa [chosenProduct,applyTwin_one]
  | cons i L ih =>
    rw [chosenProduct]
    split
    · rw [applyTwin_mul]
      exact mark_stable _ _ ih
    · exact ih

theorem bundle_estimate (θ : ℝ) (R : C → Occ k) (t : Finset C) (L : List C)
    (hl : L.Nodup) (h : ∀ c ∈ t, ∀ i ∈ R c, oddAt i X) :
    schmidtSum (applyTwin (bundle J θ R t L) X) ≤
      (∏ c ∈ (activeList L t).toFinset, markFactor θ (R c)) * schmidtSum X := by
  induction L with
  | nil => simp [bundle,chosenProduct,applyTwin_one,activeList]
  | cons c L ih =>
    rw [List.nodup_cons] at hl
    by_cases hc : c ∈ t
    · have hf : (activeList (c::L) t).toFinset = insert c (activeList L t).toFinset := by
        simp [activeList,hc]
      have hn : c ∉ (activeList L t).toFinset := fun hm => hl.1 (active_mem.mp hm).1
      have he : bundle J θ R t (c::L) = markedOp θ (regionG J (R c)) * bundle J θ R t L :=
        by simp [bundle,chosenProduct,hc]
      rw [hf,prod_insert hn,he,applyTwin_mul,mul_assoc]
      exact (mark_estimate θ (R c) _
        (fun i hi => bundle_stable θ R t L (h c hc i hi))).trans
          (mul_le_mul_of_nonneg_left (ih hl.2) (markFactor_nonneg _ _))
    · simpa only [bundle,chosenProduct,if_neg hc,activeList,List.filter_cons,
        decide_eq_true_eq] using ih hl.2

theorem bundle_price {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} {Z : Ω → Twin k J}
    {b : ℝ} (θ : ℝ) (R : C → Occ k) (t : Finset C) (L : List C)
    (hl : L.Nodup) (ht : t ⊆ L.toFinset) (hZ : recordPrice ξ Z b)
    (h : ∀ ω, ∀ c ∈ t, ∀ i ∈ R c, oddAt i (Z ω)) :
    recordPrice ξ (fun ω => applyTwin (bundle J θ R t L) (Z ω))
      ((∏ c ∈ t, markFactor θ (R c)) * b) := by
  have he : (activeList L t).toFinset = t := by
    ext c
    rw [active_mem]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (ht hc),hc⟩⟩
  apply hZ.dominate (prod_nonneg fun _ _ => markFactor_nonneg _ _)
    ((constant_entries _).twin hZ.1)
  intro ω
  simpa only [he] using bundle_estimate θ R t L hl (h ω)

end Monitoring.Twist
