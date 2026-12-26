import BondMultiEulerAverage

/-! An Euler process with vanishing Gram defects converges in matrix L² to
the same instrument.  Neither pathwise domination nor Euler completeness is assumed. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}
open Bond ProbabilityTheory

open scoped ENNReal
theorem AlmostPaired.packed_measurable (h : AlmostPaired ξ K L e) : AEStronglyMeasurable (packed K L) ξ := by
  have hm : Measurable (fun (ω : Ω) (p : Occ k × Occ k) => K ω p.1 p.2 - L ω p.1 p.2) :=
    measurable_pi_lambda _ fun p => (h.left.1 p.1 p.2).sub (h.right p.1 p.2)
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Occ k × Occ k => ℂ)).comp_aestronglyMeasurable
    hm.aestronglyMeasurable

theorem AlmostPaired.error (h : AlmostPaired ξ K L e) :
    ∃ x : MatrixError k ξ, (∀ᵐ ω ∂ξ, ∀ i j, K ω i j - L ω i j = x ω (i,j)) ∧
      ‖x‖ ^ 2 ≤ 3 * dim k * e := by
  have hd (i j : Occ k) := (entries_L2 h.left i j).sub (h.sq i j)
  have h1 (i j : Occ k) : Integrable (fun ω => ‖K ω i j - L ω i j‖ ^ 2) ξ :=
    (memLp_two_iff_integrable_sq_norm (hd i j).aestronglyMeasurable).mp (hd i j)
  have h2 (i : Occ k) : Integrable (fun ω => ∑ j, ‖K ω i j - L ω i j‖ ^ 2) ξ :=
    integrable_finset_sum univ (fun j _ => h1 i j)
  have hm : MemLp (packed K L) 2 ξ := by
    apply (memLp_two_iff_integrable_sq_norm h.packed_measurable).mpr
    simp_rw [packed_norm]
    exact integrable_finset_sum univ (fun i _ => h2 i)
  refine ⟨hm.toLp _,?_,?_⟩
  · filter_upwards [hm.coeFn_toLp] with ω hω
    rw [hω]
    exact fun _ _ => rfl
  rw [lp_norm_sq]
  simp_rw [packed_norm]
  rw [integral_finset_sum univ (fun i _ => h2 i)]
  have he (i : Occ k) : (∫ ω, ∑ j, ‖K ω i j - L ω i j‖ ^ 2 ∂ξ) =
      ∑ j, ‖(entries_L2 h.left i j).toLp _ - (h.sq i j).toLp _‖ ^ 2 := by
    rw [integral_finset_sum univ (fun j _ => h1 i j)]
    refine sum_congr rfl fun j _ => ?_
    rw [← MemLp.toLp_sub,lp_norm_sq]
    rfl
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Occ k, 3 * e := sum_le_sum fun j _ => h.column j
    _ = 3 * dim k * e := by simp [dim]; ring


def Matched (ξ : Measure Ω) (A B : ℕ → Ω → Mat k) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ n, AlmostPaired ξ (A n) (B n) (E n)

theorem Matched.strong {A B : ℕ → Ω → Mat k} (h : Matched ξ A B)
    (hm : entrywise K) (hc : strong ξ A K) : strong ξ B K := by
  obtain ⟨E,he,hp⟩ := h
  choose x hx hu using fun n => (hp n).error
  have ht : Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => Real.sqrt (3 * dim k * E n)) atTop (𝓝 0) := by
      simpa using (he.const_mul (3 * dim k)).sqrt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => norm_nonneg _) (fun n => by
        simpa using Real.sqrt_le_sqrt (hu n))
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  unfold Approximation.strong at hc ⊢
  have hz := ht'.add hc
  rw [zero_add] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => bot_le) ?_
  intro n
  have hA := (row_measurable (hp n).left.1).aestronglyMeasurable (μ:=ξ)
  have hB := (row_measurable (hp n).right).aestronglyMeasurable (μ:=ξ)
  have hK := (row_measurable hm).aestronglyMeasurable (μ:=ξ)
  have hsum := eLpNorm_add_le (hB.sub hA) (hA.sub hK) (show (1:ℝ≥0∞) ≤ 2 by norm_num)
  rw [sub_add_sub_cancel] at hsum
  have hdiff := error_norm (D:=(fun ω => rowsOf (A n ω)) - fun ω => rowsOf (B n ω))
      (x n) (hx n)
  rw [eLpNorm_sub_comm] at hdiff
  exact hsum.trans (add_le_add hdiff le_rfl)

end Monitoring.Refine
