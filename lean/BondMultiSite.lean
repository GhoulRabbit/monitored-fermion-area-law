import BondMultiNet

/-! Single-site readouts. Only two scalar diagonal second moments
and the overlap of their magnitudes enter, even if either answer
annihilates a subspace. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}
variable [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ}
    {d₁ d₂ : I → ℝ} {p₁ p₂ : Fin k → ℝ}

variable {u v : Ω → ℂ} {i : Fin k}

def atom {B : Type*} [DecidableEq B] (b : B) (w : ℝ) (x : B) := if b = x then w else 0

theorem atom_sum {B : Type*} [DecidableEq B] (b : B) (w : ℝ) (s : Finset B) :
    (∑ x ∈ s, atom b w x) = if b ∈ s then w else 0 := by simp [atom]

structure SiteLaw (ξ : Measure Ω) (u v : Ω → ℂ) (p : ℝ) : Prop where
  left : Measurable u
  right : Measurable v
  low : Integrable (fun ω => star (u ω) * u ω) ξ ∧ (∫ ω, star (u ω) * u ω ∂ξ) = 1
  high : Integrable (fun ω => star (v ω) * v ω) ξ ∧ (∫ ω, star (v ω) * v ω ∂ξ) = 1
  cross : Integrable (fun ω => ‖u ω * v ω‖) ξ ∧ (∫ ω, ‖u ω * v ω‖ ∂ξ) ≤ Real.exp (-p)

theorem SiteLaw.complete (h : SiteLaw ξ u v p) (i : Fin k) :
    Sector.complete ξ (fun ω => twoValues i (u ω) (v ω)) := by
  constructor
  · simpa only [readout,twoValues,atSite,decide_eq_true_eq] using
      readout_entries (atSite i) h.left h.right
  intro s t
  by_cases ht : s = t
  · subst t
    by_cases hi : i ∈ s
    · simpa [twoValues,hi,conjTranspose_apply,mul_diagonal] using h.high
    simpa [twoValues,hi,conjTranspose_apply,mul_diagonal] using h.low
  simp [twoValues,ht,one_apply,conjTranspose_apply,mul_diagonal,diagonal_apply,Ne.symm ht]

omit [DecidableEq I] in
theorem SiteLaw.odd (h : SiteLaw ξ u v p) (i : Fin k) (b : Bool) (y : I → ℂ)
    (X : Twin k J) (hx : oddAt i X) :
    recordPrice ξ (fun ω => actAt b (fun _ w => twoValues i (u w) (v w)) y ω X)
      (Real.exp (-p) * schmidtSum X) := by
  have he (z w : ℂ) : amp J (twoValues i z w) = readout (Twist.bit J i) z w :=
    (lifted_outcome i z w).trans (bit_readout _ _ _).symm
  cases b
  · have hm := readout_entries (Twist.bit J i) h.left h.right
    simp only [actAt,secondLeg,he,Bool.false_eq_true,if_false]
    refine ⟨(hm.product (constant_entries X)).product hm.transpose,?_⟩
    have ht (w : Ω) : readout (Twist.bit J i) (u w) (v w) * X *
        (readout (Twist.bit J i) (u w) (v w))ᵀ = (u w * v w) • X := by
      simpa only [applyTwin_kron,odd_block hx] using twin_readout (Twist.bit J i) (u w) (v w) X
    simp only [ht,schmidt_complex]
    refine ⟨h.cross.1.mul_const _,?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.cross.2 (schmidt_nonneg _)
  simpa only [actAt,secondLeg,he,if_true,odd_block hx] using
    odd_price (Twist.bit J i) h.left h.right h.cross.1 h.cross.2 X

theorem SiteLaw.net (h : SiteLaw ξ u v p) (i : Fin k) :
    Net J ends R ξ (fun _ w => twoValues i (u w) (v w)) 0 (atom i p) := by
  refine ⟨?_,fun _ => (h.complete i).1,fun _ => h.complete i,?_⟩
  · intro w
    refine ⟨[fun _ => .readout i (u w) (v w)],?_,?_⟩
    · intro G hG
      rw [List.mem_singleton] at hG
      exact Or.inl ⟨i,u w,v w,by simp [hG]⟩
    intro y
    simp [runWord,Frame.Step.run]
  intro F T S _
  simp only [Pi.zero_apply,sum_const_zero,atom_sum]
  have he := AnalyticBlock.fixed (l:=F.toList) (R:=R) (h.complete i).bound.vector
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    refine ⟨he,?_⟩
    intro b y _ X hx
    rw [zero_sub]
    exact h.odd i b y X (hx _ hi)
  rw [if_neg hi]
  exact flow_zero he

end Monitoring.Bond