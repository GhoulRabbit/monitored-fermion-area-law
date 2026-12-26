import BondSwitches
import BondSingleLimit

/-! Signed real switches suffice for both limiting record norms. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Approximation Frame Clip Sector Twist
open scoped Kronecker ComplexConjugate
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [SFinite ξ]
    {k : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    {l : List I} {R h ν τ : ℝ}
    {K : (I → ℂ) → Ω → Mat k} {B : ℕ → (I → ℂ) → Ω → Mat k}

def SwitchApprox (ξ : Measure Ω) (l : List I) (K : (I → ℂ) → Ω → Mat k)
    (h ν τ : ℝ) : Prop :=
  ∃ B : ℕ → (I → ℂ) → Ω → Mat k,
    (∀ n, budget ξ l (B n) h ν τ) ∧
    (∀ y ∈ switches l, converges ξ (fun n => B n y) (K y))

omit [SFinite ξ] in
theorem of_switch_grid (hb : ∀ n, budget ξ l (B n) h ν τ)
    (hk : ∀ y ∈ switches l, entrywise (K y))
    (hg : ∀ y ∈ switches l, grid ξ (fun n => B n y) (K y)) :
    SwitchApprox ξ l K h ν τ := by
  refine ⟨B,hb,fun y hy => (hg y hy).strong.in_measure ?_ (hk y hy)⟩
  exact fun n => ((hb n).total (le_refl 0)).entries _

omit [SFinite ξ] in
theorem switch_seq
    (hc : ∀ y ∈ switches l, converges ξ (fun n => B n y) (K y)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ᵐ ω ∂ξ, ∀ y ∈ switches l, ∀ a b,
        Tendsto (fun n => B (r n) y ω a b) atTop (𝓝 (K y ω a b)) := by
  obtain ⟨r,hr,ht⟩ := common_seq (ξ:=ξ) (s:=switches l)
    (F:=fun y n ω => rowsOf (B n y ω)) (G:=fun y ω => rowsOf (K y ω)) hc
  refine ⟨r,hr,?_⟩
  filter_upwards [ht] with ω hω
  intro y hy a b
  exact ((continuous_apply b).comp (continuous_apply a)).continuousAt.tendsto.comp (hω y hy)

theorem parityCost_nonneg (s : Finset I) (l : List I) (hr : 1 < R) :
    0 ≤ parityCost s l R h ν τ :=
  mul_nonneg (profile_nonneg _ _ hr) (by positivity)

theorem SwitchApprox.single (p : SwitchApprox ξ l K h ν τ) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup)
    (hk : ∀ y ∈ switches l, entrywise (K y)) (X : Operator (Occ k × J)) :
    recordPrice ξ (byParity s l (extension K X) 0)
      (parityCost s l R h ν τ * schmidtSum X) := by
  obtain ⟨B,hb,hc⟩ := p
  obtain ⟨r,_,ht⟩ := switch_seq hc
  refine price_limit (X:=fun n => byParity s l (extension (B (r n)) X) 0)
    (mul_nonneg (parityCost_nonneg s l hr) (schmidt_nonneg _))
    (fun n => (hb (r n)).by_single s hr hl X) (parity_entries s ?_) ?_
  · intro y hy
    have hm := amp_entries (J:=J) (hk y hy)
    unfold extension
    rw [mirror_switches hy]
    exact (hm.product (constant_entries X)).product hm.adjoint
  filter_upwards [ht] with ω hω
  apply parity_limit s
  intro y hy a b
  simp only [extension,mirror_switches hy,Matrix.mul_apply,amp,kronecker_apply,
    conjTranspose_apply,Complex.star_def]
  apply tendsto_finset_sum
  intro i _
  apply Tendsto.mul
  · exact tendsto_finset_sum _ fun j _ => ((hω y hy _ _).mul_const _).mul_const _
  exact (Complex.continuous_conj.tendsto _).comp ((hω y hy _ _).mul_const _)

omit [SFinite ξ] [Fintype J] in
theorem switch_entries (s : Finset I) (hk : ∀ y ∈ switches l, entrywise (K y)) :
    entrywise (byParity s l (bondPair J K) 0) := by
  apply parity_entries
  intro y hy i j
  simp only [bondPair,pairOp,onFirst,kronecker_apply]
  exact ((hk y hy _ _).mul measurable_const).mul ((hk y hy _ _).mul measurable_const)

theorem SwitchApprox.twin (p : SwitchApprox ξ l K h ν τ) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup)
    (hk : ∀ y ∈ switches l, entrywise (K y)) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (byParity s l (bondPair J K) 0 ω) X)
      (parityCost s l R h ν τ * schmidtSum X) := by
  obtain ⟨B,hb,hc⟩ := p
  obtain ⟨r,_,ht⟩ := switch_seq hc
  refine price_limit (mul_nonneg (parityCost_nonneg s l hr) (schmidt_nonneg _))
    (fun n => (hb (r n)).by_twin s hr hl X)
    ((switch_entries s hk).twin (constant_entries X)) ?_
  filter_upwards [ht] with ω hω
  have hpair : ∀ i j, Tendsto (fun n => byParity s l (bondPair J (B (r n))) 0 ω i j)
      atTop (𝓝 (byParity s l (bondPair J K) 0 ω i j)) := by
    apply parity_limit s
    intro y hy i j
    simp only [bondPair,pairOp,onFirst,kronecker_apply]
    exact ((hω y hy _ _).mul_const _).mul ((hω y hy _ _).mul_const _)
  intro a b
  simp only [applyTwin,of_apply,mulVec,dotProduct]
  exact tendsto_finset_sum _ fun i _ => (hpair _ _).mul_const _

end Monitoring.Bond