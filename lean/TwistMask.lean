import BoostCost

/-! A signed pairing that only sees pairs with odd parity at every marked site.
On unmarked sites the opposite boosts cancel. At a marked site with copy two
initially empty the sign changes under the flip and the squared terms add. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*}

def sign (q b : Occ k) : ℝ := (-1)^(q ∩ b).card

def wgt (q a b : Occ k) : ℝ := if q ⊆ a ∆ b then sign q b else 0

def empty (q : Occ k) (X : Twin k J) : Prop :=
  ∀ u v, X u v ≠ 0 → Disjoint q v.1

theorem sign_toggle (q b : Occ k) (j : Fin k) :
    sign q (b ∆ {j}) = if j ∈ q then -(sign q b) else sign q b := by
  have he : q ∩ (b ∆ {j}) = (q ∩ b) ∆ (q ∩ {j}) := by
    ext a
    by_cases ha : a ∈ q <;> simp [mem_symmDiff,ha]
  have hz := sign_xor (q ∩ b) (q ∩ {j})
  unfold sign
  rw [he]
  by_cases hj : j ∈ q
  · have e : q ∩ {j} = {j} := by
      ext a
      by_cases h : a = j <;> simp [h,hj]
    rw [e] at hz ⊢
    rw [if_pos hj]
    apply Complex.ofReal_injective
    simpa using hz
  · have e : q ∩ {j} = ∅ := by
      ext a
      by_cases h : a = j <;> simp [h,hj]
    rw [if_neg hj,e]
    congr 2
    ext a
    simp [mem_symmDiff]

theorem wgt_toggle (q a b : Occ k) (j : Fin k) :
    wgt q (a ∆ {j}) (b ∆ {j}) =
      if j ∈ q then -(wgt q a b) else wgt q a b := by
  simp only [wgt,xor_both,sign_toggle]
  split_ifs <;> simp

theorem keep_empty (s : ℝ) {q : Occ k} {X : Twin k J}
    {j : Fin k} (hj : j ∉ q) (hx : empty q X) :
    empty q (boostSite s j X) := by
  intro a b h
  by_contra hn
  have hz : X a b = 0 := Classical.byContradiction fun ne => hn (hx a b ne)
  have hz' : X (flipCopy {j} a) (flipCopy {j} b) = 0 := by
    by_contra ne
    apply hn
    refine Finset.disjoint_left.mpr fun i hi hb => ?_
    apply Finset.disjoint_left.mp (hx _ _ ne) hi
    have ij : i ≠ j := by rintro rfl; exact hj hi
    simp [flipCopy,mem_symmDiff,hb,ij]
  simp [boostSite,hyperbolicGate,pairFlip,hz,hz'] at h

theorem rest_empty (s : ℝ) {q : Occ k} {X : Twin k J}
    (hx : empty q X) {rest : List (Fin k)} (hd : ∀ i ∈ rest, i ∉ q) :
    empty q (boost s rest X) := by
  induction rest with
  | nil => exact hx
  | cons j l ih =>
    exact keep_empty s (hd _ List.mem_cons_self) (ih fun i hi => hd _ (List.mem_cons_of_mem _ hi))

theorem cut_empty {q : Occ k} {X : Twin k J}
    (hx : empty q X) {j : Fin k} (hj : j ∈ q) : empty {j} X := by
  intro a b hab
  exact Disjoint.mono_left (singleton_subset_iff.mpr hj) (hx a b hab)

end Monitoring.Twist
