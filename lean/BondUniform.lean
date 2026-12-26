import BondParityLimit

/-! Only the finite products are analytic. Uniform bounds on their
moment exponents transfer through the finite signed-switch grid. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Approximation Frame Clip Sector Twist
open scoped Kronecker ComplexConjugate
variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [SFinite ξ]
    {k : ℕ} {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    {l : List I} {R c : ℝ}
    {K : (I → ℂ) → Ω → Mat k}

def UniformApprox (ξ : Measure Ω) (l : List I) (K : (I → ℂ) → Ω → Mat k)
    (R c : ℝ) : Prop :=
  ∃ B : ℕ → (I → ℂ) → Ω → Mat k,
    (∀ n, AnalyticBlock ξ l R (B n) c) ∧
    (∀ y ∈ switches l, converges ξ (fun n => B n y) (K y))

def polyCost (s : Finset I) (l : List I) (R c : ℝ) :=
  profile s l.toFinset R * Real.exp c

theorem polyCost_nonneg (s : Finset I) (l : List I) (hr : 1 < R) :
    0 ≤ polyCost s l R c :=
  mul_nonneg (profile_nonneg _ _ hr) (Real.exp_pos _).le

theorem AnalyticBlock.by_twin (p : AnalyticBlock ξ l R K c) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (byParity s l (bondPair J K) 0 ω) X)
      (polyCost s l R c * schmidtSum X) := by
  rw [parity_twin,polyCost,mul_assoc]
  apply parity_mixed s l 0 hr hl (regular_twin (regular_pair p.regular) X)
  intro y hy _
  have hv := (p.cost y (fun i h => (hy i h).le)).spectator (J:=J)
  refine ⟨?_,?_⟩
  · simp only [bondPair,pairOp,applyTwin_kron]
    exact (hv.1.product (constant_entries X)).product hv.1.transpose
  · exact instrument_twin hv X

theorem AnalyticBlock.by_single (p : AnalyticBlock ξ l R K c) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup) (X : Operator (Occ k × J)) :
    recordPrice ξ (byParity s l (extension K X) 0) (polyCost s l R c * schmidtSum X) := by
  rw [polyCost,mul_assoc]
  apply parity_mixed s l 0 hr hl (p.instrument X)
  exact fun y hy _ => p.physical y hy X

theorem UniformApprox.single (p : UniformApprox ξ l K R c) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup)
    (hk : ∀ y ∈ switches l, entrywise (K y)) (X : Operator (Occ k × J)) :
    recordPrice ξ (byParity s l (extension K X) 0)
      (polyCost s l R c * schmidtSum X) := by
  obtain ⟨B,hb,hc⟩ := p
  obtain ⟨r,_,ht⟩ := switch_seq hc
  refine price_limit (X:=fun n => byParity s l (extension (B (r n)) X) 0)
    (mul_nonneg (polyCost_nonneg s l hr) (schmidt_nonneg _))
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

theorem UniformApprox.twin (p : UniformApprox ξ l K R c) (s : Finset I)
    (hr : 1 < R) (hl : l.Nodup)
    (hk : ∀ y ∈ switches l, entrywise (K y)) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (byParity s l (bondPair J K) 0 ω) X)
      (polyCost s l R c * schmidtSum X) := by
  obtain ⟨B,hb,hc⟩ := p
  obtain ⟨r,_,ht⟩ := switch_seq hc
  refine price_limit (mul_nonneg (polyCost_nonneg s l hr) (schmidt_nonneg _))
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