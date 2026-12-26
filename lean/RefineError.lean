import RefineCompose

/-! # From mixed Gram estimates to the exact Hilbert–Schmidt error -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


theorem lp_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : Ω → H} (hu : MemLp u 2 ξ) :
    ‖hu.toLp u‖ ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂ξ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with ω h
  rw [h,real_inner_self_eq_norm_sq]

def packed (K L : Ω → Mat k) (ω : Ω) : EuclideanSpace ℂ (Occ k × Occ k) :=
  (WithLp.equiv 2 _).symm fun p => K ω p.1 p.2 - L ω p.1 p.2

omit [MeasurableSpace Ω] in
theorem packed_norm (K L : Ω → Mat k) (ω : Ω) :
    ‖packed K L ω‖ ^ 2 = ∑ i, ∑ j, ‖K ω i j - L ω i j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

theorem Paired.packed_measurable (h : Paired ξ K L e) : AEStronglyMeasurable (packed K L) ξ := by
  have hm : Measurable (fun (ω : Ω) (p : Occ k × Occ k) => K ω p.1 p.2 - L ω p.1 p.2) :=
    measurable_pi_lambda _ fun p => (h.left.1 p.1 p.2).sub (h.right.1 p.1 p.2)
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Occ k × Occ k => ℂ)).comp_aestronglyMeasurable
    hm.aestronglyMeasurable

theorem Paired.error (h : Paired ξ K L e) :
    ∃ x : MatrixError k ξ, (∀ᵐ ω ∂ξ, ∀ i j, K ω i j - L ω i j = x ω (i,j)) ∧
      ‖x‖ ^ 2 ≤ 2 * dim k * e := by
  have hd (i j : Occ k) := (entries_L2 h.left i j).sub (entries_L2 h.right i j)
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
      ∑ j, ‖(entries_L2 h.left i j).toLp _ - (entries_L2 h.right i j).toLp _‖ ^ 2 := by
    rw [integral_finset_sum univ (fun j _ => h1 i j)]
    refine sum_congr rfl fun j _ => ?_
    rw [← MemLp.toLp_sub,lp_norm_sq]
    rfl
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Occ k, 2 * e := sum_le_sum fun j _ => h.column j
    _ = 2 * dim k * e := by simp [dim]; ring

end Monitoring.Refine
