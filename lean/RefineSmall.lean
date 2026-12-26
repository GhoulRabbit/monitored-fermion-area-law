import RefineCells

/-! # Single-entry estimates for a weakly centered physical pulse

Near is needed only for Wiener records and deterministic pulses, which
have probability laws. A readout with counting law is handled by Cells.jump.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


abbrev Near (ξ : Measure Ω) (K : Ω → Mat k) (e : ℝ) :=
  Paired ξ (fun _ => (1 : Mat k)) K e

theorem one_norm (i j : Occ k) : ‖(1 : Mat k) i j‖ ≤ 1 := by
  by_cases hi : i = j <;> simp [Matrix.one_apply,hi]

structure Small (ξ : Measure Ω) (u : Ω → ℂ) (e : ℝ) : Prop where
  meas : Measurable u
  sq : MemLp u 2 ξ
  norm : ‖sq.toLp _‖ ^ 2 ≤ 2 * e
  mean : ‖∫ ω, u ω ∂ξ‖ ≤ e

theorem Small.nonneg {u : Ω → ℂ} (h : Small ξ u e) : 0 ≤ e :=
  (norm_nonneg _).trans h.mean

theorem Small.pair {u v : Ω → ℂ} (h : Small ξ u e) (a : Small ξ v e) :
    ‖∫ ω, star (u ω) * v ω ∂ξ‖ ≤ 2 * e := by
  rw [(toL2_inner h.sq a.sq).2]
  apply (norm_inner_le_norm _ _).trans
  nlinarith only [h.norm,a.norm,sq_nonneg (‖h.sq.toLp _‖ - ‖a.sq.toLp _‖)]

variable [IsProbabilityMeasure ξ]

omit [IsProbabilityMeasure ξ] in
theorem Paired.mean_one (h : Near ξ K e) (i j : Occ k) :
    ‖(∫ ω, K ω i j ∂ξ) - (1 : Mat k) i j‖ ≤ e := by
  simpa only [cross_apply,conjTranspose_one,one_mul] using h.bound i j

theorem Paired.small (h : Near ξ K e) (i j : Occ k) :
    Small ξ (fun ω => K ω i j - (1 : Mat k) i j) e := by
  have hi := entries_L2 h.left i j
  have hk := entries_L2 h.right i j
  refine ⟨(h.right.1 i j).sub measurable_const,hk.sub hi,?_,?_⟩
  · change ‖(hk.sub hi).toLp _‖ ^ 2 ≤ 2 * e
    rw [MemLp.toLp_sub,norm_sub_rev]
    exact (single_le_sum (f:=fun r =>
      ‖(entries_L2 h.left r j).toLp _ - (entries_L2 h.right r j).toLp _‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.column j)
  · rw [integral_sub (hk.integrable (by norm_num)) (integrable_const _)]
    simpa using h.mean_one i j

theorem Paired.mix_small (h : Near ξ K e) {u : Ω → ℂ} (a : Small ξ u e)
    (i j : Occ k) : ‖∫ ω, star (K ω i j) * u ω ∂ξ‖ ≤ 3 * e := by
  let v := fun ω => K ω i j - (1 : Mat k) i j
  have hv : Small ξ v e := h.small i j
  have hi := entries_L2 h.left i j
  have he (ω : Ω) : star (K ω i j) * u ω =
      star (v ω) * u ω + star ((1 : Mat k) i j) * u ω := by
    unfold v
    rw [star_sub,sub_mul,sub_add_cancel]
  simp_rw [he]
  rw [integral_add (toL2_inner hv.sq a.sq).1 (toL2_inner hi a.sq).1,integral_const_mul,
    show 3 * e = 2 * e + e by ring]
  refine (norm_add_le _ _).trans (add_le_add (hv.pair a) ?_)
  rw [norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (one_norm i j)).trans a.mean

theorem Paired.moment (h : Near ξ K e) (i j a b : Occ k) :
    ‖weight ξ K K i a j b - star ((1 : Mat k) i j) * (1 : Mat k) a b‖ ≤ 4 * e := by
  have h1 := (toL2_inner (entries_L2 h.right i j) (entries_L2 h.right a b)).1
  have h2 := (toL2_inner (entries_L2 h.right i j) (entries_L2 h.left a b)).1
  have h3 := h.mix_small (h.small a b) i j
  simp only [mul_sub] at h3
  rw [integral_sub h1 h2,integral_mul_const] at h3
  have h4 := h.mean_one i j
  have hr (g : Ω → ℂ) : (∫ ω, star (g ω) ∂ξ) = star (∫ ω, g ω ∂ξ) := integral_conj
  rw [hr (fun ω => K ω i j)] at h3
  unfold weight
  rw [← sub_add_sub_cancel _ (star (∫ ω, K ω i j ∂ξ) * (1 : Mat k) a b),
    show 4 * e = 3 * e + e by ring]
  refine (norm_add_le _ _).trans (add_le_add h3 ?_)
  rw [← sub_mul,← star_sub,norm_mul,norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) (one_norm a b)).trans h4


end Monitoring.Refine
