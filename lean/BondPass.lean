import TwistBondStep
import BondMobius
import LimitGrid

/-! Lower semicontinuity of a recorded trace norm. A single increasing
subsequence suffices for the finite family of Boolean configurations.
No pointwise holomorphic version of a continuum solution is required. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Filter Topology Approximation Frame Clip Sector Twist
open scoped Kronecker
variable {Ω D I E : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    [Fintype D] [DecidableEq D]

theorem price_limit {X : ℕ → Ω → Operator D} {Y : Ω → Operator D} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ n, recordPrice ξ (X n) b) (hy : entrywise Y)
    (ht : ∀ᵐ ω ∂ξ, ∀ i j,
      Tendsto (fun n => X n ω i j) atTop (𝓝 (Y ω i j))) :
    recordPrice ξ Y b := by
  refine ⟨hy,pass_cost (f:=fun n ω => schmidtSum (X n ω)) hb (measurable_schmidt hy)
    (fun _ => schmidt_nonneg _) (fun n => (hx n).2.1)
    (fun _ _ => schmidt_nonneg _) (fun n => (hx n).2.2) ?_⟩
  filter_upwards [ht] with ω hω
  obtain ⟨U,hu,_,hu'⟩ := polar_witness (Y ω)
  refine ⟨fun n => (X n ω * Uᴴ).trace.re,?_,Eventually.of_forall (fun _ => schmidt_dual _ hu)⟩
  rw [schmidtSum,← hu']
  apply Complex.continuous_re.continuousAt.tendsto.comp
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  exact tendsto_finset_sum univ fun i _ =>
    tendsto_finset_sum univ fun j _ => (hω i j).mul_const _

theorem common_seq [MetricSpace E] {s : Finset I}
    {F : I → ℕ → Ω → E} {G : I → Ω → E}
    (h : ∀ i ∈ s, TendstoInMeasure ξ (F i) atTop (G i)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ᵐ ω ∂ξ, ∀ i ∈ s, Tendsto (fun n => F i (r n) ω) atTop (𝓝 (G i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,hs⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨v,hv,ha⟩ := ((h i (mem_insert_self i s)).comp hr.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨r ∘ v,hr.comp hv,?_⟩
    filter_upwards [hs,ha] with ω ho hn
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hn
    exact (ho j hj).comp hv.tendsto_atTop

variable {k : ℕ} {J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    {l : List I} {K : (I → ℂ) → Ω → Mat k} {B : ℕ → (I → ℂ) → Ω → Mat k}

theorem boolean_seq
    (hc : ∀ s ⊆ l.toFinset,
      converges ξ (fun n => B n (activate s)) (K (activate s))) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ᵐ ω ∂ξ, ∀ s ∈ l.toFinset.powerset, ∀ a b,
        Tendsto (fun n => B (r n) (activate s) ω a b)
          atTop (𝓝 (K (activate s) ω a b)) := by
  obtain ⟨r,hr,ht⟩ := common_seq (ξ:=ξ) (s:=l.toFinset.powerset)
    (F:=fun s n ω => rowsOf (B n (activate s) ω)) (G:=fun s ω => rowsOf (K (activate s) ω))
    (fun s hs => hc s (mem_powerset.mp hs))
  refine ⟨r,hr,?_⟩
  filter_upwards [ht] with ω hω
  intro s hs a b
  exact ((continuous_apply b).comp (continuous_apply a)).continuousAt.tendsto.comp (hω s hs)

omit [Fintype J] [MeasurableSpace Ω] in
theorem pair_limit {ω : Ω}
    (h : ∀ s ∈ l.toFinset.powerset, ∀ a b,
        Tendsto (fun n => B n (activate s) ω a b)
          atTop (𝓝 (K (activate s) ω a b))) (hl : l.Nodup)
    (a b : (Occ k × J) × (Occ k × J)) :
    Tendsto (fun n => mixed l (bondPair J (B n)) 0 ω a b)
      atTop (𝓝 (mixed l (bondPair J K) 0 ω a b)) := by
  simp_rw [mixed_zero hl]
  simp only [coefficient,Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    bondPair,pairOp,onFirst,kronecker_apply]
  exact tendsto_finset_sum _ fun s hs => Tendsto.const_mul _
    (((h s hs _ _).mul_const _).mul ((h s hs _ _).mul_const _))

theorem twin_limit
    (hc : ∀ s ⊆ l.toFinset,
      converges ξ (fun n => B n (activate s)) (K (activate s))) (hl : l.Nodup)
    (X : Twin k J) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂ξ, ∀ a b,
    Tendsto (fun n => applyTwin (mixed l (bondPair J (B (r n))) 0 ω) X a b) atTop
      (𝓝 (applyTwin (mixed l (bondPair J K) 0 ω) X a b)) := by
  obtain ⟨r,hr,ht⟩ := boolean_seq hc
  refine ⟨r,hr,?_⟩
  filter_upwards [ht] with ω hω
  intro a b
  simp only [applyTwin,of_apply,mulVec,dotProduct]
  exact tendsto_finset_sum _ fun i _ =>
    (pair_limit (B:=fun n => B (r n)) hω hl (a,b) i).mul_const _

end Monitoring.Bond