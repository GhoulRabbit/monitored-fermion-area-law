import BondGateSymmetry
import BondMultiCharge
import TwistSite

/-! The two actions have a common multiplicative rule. A site missed
by every nonzero switch has an unchanged occupation on each leg,
including the reflected leg of the ordinary instrument. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}

def clamp (F T : Finset I) (y : I → ℂ) (i : I) : ℂ :=
  if i ∈ F then y i else activate T i

def shield (ends : I → Occ k) (F T : Finset I) (S : Occ k) : Prop :=
  ∀ i ∈ S, ∀ e ∈ F ∪ T, i ∉ ends e

def secondLeg (J : Type*) [DecidableEq J] (b : Bool) (K : (I → ℂ) → Ω → Mat k)
    (y : I → ℂ) (ω : Ω) :=
  if b then (amp J (K (mirror y) ω))ᴴ else (amp J (K y ω))ᵀ

def actAt (b : Bool) (K : (I → ℂ) → Ω → Mat k) (y : I → ℂ) (ω : Ω) (X : Twin k J) :=
  amp J (K y ω) * X * secondLeg J b K y ω

omit [DecidableEq I] in
theorem actAt_mul (b : Bool) (y : I → ℂ) (u : Ω × Λ) (X : Twin k J) :
    actAt b (fun z (v : Ω × Λ) => L z v.2 * K z v.1) y u X =
      actAt b L y u.2 (actAt b K y u.1 X) := by
  have h (A B : Mat k) : amp J (A * B) = amp J A * amp J B := by
    rw [amp,amp,amp,← mul_kronecker_mul,Matrix.mul_one]
  cases b <;> simp only [actAt,secondLeg,h,transpose_mul,conjTranspose_mul,
    Bool.false_eq_true,if_true,if_false,Matrix.mul_assoc]

theorem shield.grade_fixed (hs : shield ends F T S) (hg : gates ends K)
    {i : Fin k} (hi : i ∈ S) (y : I → ℂ) (ω : Ω) :
    K (clamp F T y) ω = grade (atSite i) (K (clamp F T y) ω) := by
  have ht : toggled (fun e => decide (i ∈ ends e)) (clamp F T y) = clamp F T y := by
    funext e
    by_cases he : e ∈ F ∪ T
    · simp [toggled,hs i hi e he,character]
    rw [mem_union,not_or] at he
    simp [toggled,clamp,he.1,activate,he.2]
  have hf := hg.flip i (clamp F T y) ω
  rwa [ht] at hf

omit [Fintype J] [DecidableEq I] in
theorem preserve_bit {i : Fin k} {A : Mat k} (ha : A = grade (atSite i) A)
    {r s : Occ k × J} (h : amp J A r s ≠ 0) : i ∈ r.1 ↔ i ∈ s.1 := by
  have he := congrArg (fun B : Mat k => B r.1 s.1) ha
  dsimp only at he
  rw [grade_entries] at he
  have hn : A r.1 s.1 ≠ 0 := by
    simp only [amp,kronecker_apply] at h
    exact left_ne_zero_of_mul h
  by_cases hr : i ∈ r.1 <;> by_cases hs : i ∈ s.1 <;>
    simp [hr,hs,atSite] at he ⊢ <;> exact hn (by linear_combination he / 2)

theorem shield.stable (hs : shield ends F T S) (hg : gates ends K)
    (b : Bool) (y : I → ℂ) (ω : Ω) {X : Twin k J} (hx : oddOn S X) :
    oddOn S (actAt b (fun z => K (clamp F T z)) y ω X) := by
  intro i hi r s hr
  have h : ∃ j, (amp J (K (clamp F T y) ω) * X) r j *
      secondLeg J b (fun z => K (clamp F T z)) y ω j s ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    exact hr (Finset.sum_eq_zero fun j _ => Classical.byContradiction fun hj => hn ⟨j,hj⟩)
  obtain ⟨j,hj⟩ := h
  have gj := right_ne_zero_of_mul hj
  have eq2 : i ∈ s.1 ↔ i ∈ j.1 := by
    cases b
    · exact preserve_bit (hs.grade_fixed hg hi y ω) gj
    simp only [secondLeg,if_true,conjTranspose_apply,ne_eq,star_eq_zero] at gj
    exact preserve_bit (hs.grade_fixed hg hi (mirror y) ω) gj
  have h' : ∃ l, amp J (K (clamp F T y) ω) r l * X l j ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    exact left_ne_zero_of_mul hj (Finset.sum_eq_zero fun l _ =>
      Classical.byContradiction fun hl => hn ⟨l,hl⟩)
  obtain ⟨l,hl⟩ := h'
  have eq1 := preserve_bit (hs.grade_fixed hg hi y ω) (left_ne_zero_of_mul hl)
  simpa only [mem_symmDiff,eq1,eq2] using hx i hi l j (right_ne_zero_of_mul hl)

end Monitoring.Bond