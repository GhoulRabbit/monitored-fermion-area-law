import RefineAveraged

/-! # Joint Gram control when the second instrument is an Euler approximation. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

structure AlmostPaired (ξ : Measure Ω) (K L : Ω → Mat k) (e : ℝ) : Prop where
  left : Sector.complete ξ K
  right : entrywise L
  sq : square ξ L
  bound : ∀ i j, ‖cross ξ K L i j - (1 : Mat k) i j‖ ≤ e
  self : ∀ i j, ‖cross ξ L L i j - (1 : Mat k) i j‖ ≤ e

theorem almost_self (h : Sector.complete ξ K) : AlmostPaired ξ K K 0 :=
  ⟨h,h.1,entries_L2 h,(paired_self h).bound,(paired_self h).bound⟩

theorem AlmostPaired.nonneg (h : AlmostPaired ξ K L e) : 0 ≤ e :=
  (norm_nonneg _).trans (h.bound ∅ ∅)

theorem AlmostPaired.mono (h : AlmostPaired ξ K L e) (hed : e ≤ d) :
    AlmostPaired ξ K L d := ⟨h.left,h.right,h.sq,
      fun i j => (h.bound i j).trans hed,fun i j => (h.self i j).trans hed⟩

theorem AlmostPaired.column (h : AlmostPaired ξ K L e) (i : Occ k) :
    ∑ r, ‖(entries_L2 h.left r i).toLp _ - (h.sq r i).toLp _‖ ^ 2 ≤ 3 * e := by
  have hp := (Complex.abs_re_le_norm _).trans (h.bound i i)
  have hq := (Complex.abs_re_le_norm _).trans (h.self i i)
  rw [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries (entries_L2 h.left) h.sq i i).2, Complex.re_sum] at hp
  rw [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries h.sq h.sq i i).2, Complex.re_sum] at hq
  have hre (v : Lp ℂ 2 ξ) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  simp only [hre] at hq
  simp only [norm_sub_sq (𝕜:=ℂ), RCLike.re_to_complex, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum]
  rw [column_norm h.left]
  linarith only [(abs_le.mp hp).1,(abs_le.mp hq).2]


end Monitoring.Refine
