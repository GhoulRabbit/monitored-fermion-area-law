import TwistSite

/-! Project only the sites in the specified blocks. Summing over the
exterior sector labels gives this partial projection exactly. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset
open scoped symmDiff
variable {k : ℕ} {J : Type*} [DecidableEq J]

def agrees (D s a : Occ k) : Prop := ∀ i ∈ D, (i ∈ a ↔ i ∈ s)

instance (D s a : Occ k) : Decidable (agrees D s a) := by
  unfold agrees
  infer_instance

def mask (J : Type*) [DecidableEq J] (D s : Occ k) : DoubleOp (Occ k × J) :=
  diagonal fun a => if agrees D s (oddLabel a) then 1 else 0

theorem mask_sum (D s : Occ k) :
    (∑ a : Occ k with agrees D s a, sector J a) = mask J D s := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply,sector,mask]
  · simp [Matrix.sum_apply,sector,mask,diagonal_apply_ne _ h]

theorem mask_insert_iff (D s a : Occ k) (i : Fin k) :
    agrees (insert i D) s a ↔ (i ∈ a ↔ i ∈ s) ∧ agrees D s a := by
  simp [agrees]

variable [Fintype J]

theorem mask_at (D s : Occ k) (X : Twin k J) (x y : Occ k × J) :
    applyTwin (mask J D s) X x y = if agrees D s (x.1 ∆ y.1) then X x y else 0 := by
  simp [mask,applyTwin,mulVec_diagonal,oddLabel,pairVec]

theorem mask_insert (i : Fin k) (D s : Occ k) (X : Twin k J) :
    applyTwin (mask J (insert i D) s) X =
      parityBlock (bit J i) (decide (i ∈ s)) (applyTwin (mask J D s) X) := by
  ext x y
  simp only [parityBlock,of_apply,mask_at]
  by_cases hx : i ∈ x.1 <;> by_cases hy : i ∈ y.1 <;> by_cases hs : i ∈ s <;>
    simp [mask_insert_iff,bit,mem_symmDiff,hx,hy,hs]

theorem mask_price (D s : Occ k) (X : Twin k J) :
    schmidtSum (applyTwin (mask J D s) X) ≤ schmidtSum X := by
  induction D using Finset.induction_on with
  | empty =>
    have hn : applyTwin (mask J ∅ s) X = X := by ext i j; simp [mask_at,agrees]
    exact le_of_eq (congrArg schmidtSum hn)
  | @insert i D _ ih =>
    rw [mask_insert]
    exact (parity_price _ _ _).trans ih

theorem mask_odd (D s : Occ k) (X : Twin k J) :
    oddOn (D ∩ s) (applyTwin (mask J D s) X) := by
  intro j hj x y h
  rw [mask_at] at h
  split at h
  next e => exact (e j (mem_inter.mp hj).1).mpr (mem_inter.mp hj).2
  · contradiction

end Monitoring.Twist
