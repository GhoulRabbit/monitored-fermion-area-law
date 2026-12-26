import RefineEuler

/-! Conditional Euler estimates survive averaging over arbitrarily many clock histories. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}
open Bond ProbabilityTheory

theorem AlmostPaired.norm_bound (h : AlmostPaired ξ K L e) (r i : Occ k) :
    ‖(h.sq r i).toLp _‖ ^ 2 ≤ 1 + e := by
  have hq := (Complex.abs_re_le_norm _).trans (h.self i i)
  rw [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    (cross_entries h.sq h.sq i i).2, Complex.re_sum] at hq
  have hre (v : Lp ℂ 2 ξ) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  simp only [hre] at hq
  exact (single_le_sum (f:=fun s => ‖(h.sq s i).toLp _‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ r)).trans (by linarith only [(abs_le.mp hq).2])

theorem AlmostPaired.congr (h : AlmostPaired ξ K L e) (hx : entrywise X) (hy : entrywise Y)
    (hk : K =ᵐ[ξ] X) (hl : L =ᵐ[ξ] Y) : AlmostPaired ξ X Y e := by
  have eq : (fun ω => (K ω)ᴴ * K ω) =ᵐ[ξ] (fun ω => (X ω)ᴴ * X ω) :=
    hk.mono fun _ he => by simp [he]
  refine ⟨⟨hx,fun i j => ?_⟩,hy,fun i j => (memLp_congr_ae (hl.mono fun _ he =>
    congrArg (fun v => v i j) he)).mp (h.sq i j),fun i j => ?_,fun i j => ?_⟩
  · have he := eq.mono (fun _ hh => congrArg (fun v => v i j) hh)
    exact ⟨(h.left.2 i j).1.congr he,(integral_congr_ae he).symm.trans (h.left.2 i j).2⟩
  · have he : cross ξ K L i j = cross ξ X Y i j := by
      apply integral_congr_ae
      filter_upwards [hk,hl] with ω hu hv
      simp [hu,hv]
    rw [← he]
    exact h.bound i j
  have he : cross ξ L L i j = cross ξ Y Y i j := by
    apply integral_congr_ae
    filter_upwards [hl] with ω hu
    simp [hu]
  rw [← he]
  exact h.self i j

variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} {κ : Kernel Λ Ω}
    [IsProbabilityMeasure ρ]

theorem average_euler_square (hm : entrywise L)
    (h : ∀ᵐ a ∂ρ, AlmostPaired (κ a) K L e) : square (κ ∘ₘ ρ) L := by
  intro i j
  apply (memLp_two_iff_integrable_sq_norm (hm i j).aestronglyMeasurable).mpr
  have hg : Measurable (fun ω => ‖L ω i j‖ ^ 2) := (hm i j).norm.pow_const 2
  have hv := hg.aestronglyMeasurable (μ:=(κ ∘ₖ Kernel.const Unit ρ) ())
  apply (average_integrable_iff hv).mpr
  constructor
  · filter_upwards [h] with a ha
    exact (memLp_two_iff_integrable_sq_norm (hm i j).aestronglyMeasurable).mp (ha.sq i j)
  · apply (integrable_const (1+e)).mono'
      (hv.norm.integral_kernel_comp (η:=κ) (κ:=Kernel.const Unit ρ) (a:=()))
    filter_upwards [h] with a ha
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [← lp_norm_sq (ha.sq i j),Real.norm_of_nonneg (sq_nonneg _)]
    exact ha.norm_bound i j

theorem average_error (hk : square (κ ∘ₘ ρ) K) (hl : square (κ ∘ₘ ρ) L)
    (h : ∀ᵐ a ∂ρ, ∀ i j, ‖cross (κ a) K L i j - (1:Mat k) i j‖ ≤ e)
    (i j : Occ k) : ‖cross (κ ∘ₘ ρ) K L i j - (1:Mat k) i j‖ ≤ e := by
  have hi := (cross_entries hk hl i j).1
  rw [cross_apply,average_integral hi]
  have hc : (∫ _ : Λ, (1 : Mat k) i j ∂ρ) = (1 : Mat k) i j := by simp
  rw [← hc,← integral_sub (integral_average_integrable hi) (integrable_const _)]
  have hb : ∀ᵐ a ∂ρ, ‖cross (κ a) K L i j - (1 : Mat k) i j‖ ≤ e :=
    h.mono fun _ hu => hu i j
  simpa only [cross_apply,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (f:=fun a => cross (κ a) K L i j - (1 : Mat k) i j) hb)

theorem average_almost (hm : entrywise K) (hl : entrywise L)
    (h : ∀ᵐ a ∂ρ, AlmostPaired (κ a) K L e) : AlmostPaired (κ ∘ₘ ρ) K L e := by
  have hk := average_complete hm (κ:=κ) (h.mono fun _ hu => hu.left)
  have hy := average_euler_square hl h
  exact ⟨hk,hl,hy,average_error (entries_L2 hk) hy (h.mono fun _ hu => hu.bound),
    average_error hy hy (h.mono fun _ hu => hu.self)⟩

end Monitoring.Refine
