import BondRefinement

/-!
# Mixed Gram matrices of two record operators

An entrywise mixed Gram estimate compares two complete instruments over
the same record measure. Counting measure on the readout labels is allowed.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

def cross (ξ : Measure Ω) (K L : Ω → Mat k) : Mat k :=
  Matrix.of fun i j => ∫ ω, ((K ω)ᴴ * L ω) i j ∂ξ

theorem cross_apply (ξ : Measure Ω) (K L : Ω → Mat k) (i j : Occ k) :
    cross ξ K L i j = ∫ ω, ((K ω)ᴴ * L ω) i j ∂ξ := rfl

theorem cross_entries (hk : square ξ K) (hl : square ξ L) (i j : Occ k) :
    Integrable (fun ω => ((K ω)ᴴ * L ω) i j) ξ ∧
      cross ξ K L i j = ∑ r, ⟪(hk r i).toLp _, (hl r j).toLp _⟫_ℂ := by
  have hp (r : Occ k) (_ : r ∈ univ) := (toL2_inner (hk r i) (hl r j)).1
  simp only [cross_apply, Matrix.mul_apply, conjTranspose_apply]
  refine ⟨integrable_finset_sum univ hp, ?_⟩
  rw [integral_finset_sum univ hp]
  exact sum_congr rfl fun r _ => (toL2_inner (hk r i) (hl r j)).2

theorem cross_self (hk : Sector.complete ξ K) : cross ξ K K = 1 := by
  ext i j
  exact (hk.2 i j).2

theorem column_norm (hk : Sector.complete ξ K) (i : Occ k) :
    ∑ r, ‖(entries_L2 hk r i).toLp _‖ ^ 2 = 1 := by
  have he := congrArg Complex.re (((entries_L2 hk).gram i i).2.symm.trans (hk.2 i i).2)
  have hre (v : Lp ℂ 2 ξ) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  simpa only [Complex.re_sum, hre, Matrix.one_apply_eq, Complex.one_re] using he

theorem entry_norm (hk : Sector.complete ξ K) (r i : Occ k) :
    ‖(entries_L2 hk r i).toLp _‖ ≤ 1 := by
  have hh := (single_le_sum (f:=fun s => ‖(entries_L2 hk s i).toLp _‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ r)).trans_eq (column_norm hk i)
  nlinarith only [hh, sq_nonneg (‖(entries_L2 hk r i).toLp _‖ - 1)]

theorem cross_weight_le_one (hk : Sector.complete ξ K) (hl : Sector.complete ξ L)
    (r s i j : Occ k) :
    ‖∫ ω, star (K ω r i) * L ω s j ∂ξ‖ ≤ 1 := by
  rw [(toL2_inner (entries_L2 hk r i) (entries_L2 hl s j)).2]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_one₀ (entry_norm hk r i) (norm_nonneg _) (entry_norm hl s j))

/-- Comparability makes no assumption about the increments internal to a cell. -/
structure Paired (ξ : Measure Ω) (K L : Ω → Mat k) (e : ℝ) : Prop where
  left : Sector.complete ξ K
  right : Sector.complete ξ L
  bound : ∀ i j, ‖cross ξ K L i j - (1 : Mat k) i j‖ ≤ e

theorem paired_self (hk : Sector.complete ξ K) : Paired ξ K K 0 :=
  ⟨hk, hk, fun i j => by rw [cross_self hk, sub_self, norm_zero]⟩

theorem Paired.mono (h : Paired ξ K L e) (he : e ≤ d) : Paired ξ K L d :=
  ⟨h.left, h.right, fun i j => (h.bound i j).trans he⟩

theorem Paired.column (h : Paired ξ K L e) (i : Occ k) :
    ∑ r, ‖(entries_L2 h.left r i).toLp _ - (entries_L2 h.right r i).toLp _‖ ^ 2 ≤
      2 * e := by
  have hp := (Complex.abs_re_le_norm _).trans (h.bound i i)
  rw [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries (entries_L2 h.left) (entries_L2 h.right) i i).2, Complex.re_sum] at hp
  simp only [norm_sub_sq (𝕜:=ℂ), RCLike.re_to_complex, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum]
  rw [column_norm h.left, column_norm h.right]
  linarith only [(abs_le.mp hp).1]

end Monitoring.Refine
