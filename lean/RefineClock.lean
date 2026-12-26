import RefineCoordinates
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Averaging over clock histories

Given the clock schedule, the reference record law is a kernel.
It may include unnormalized counting measure on all recorded answers.
The outer clock law alone is required to be a probability.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open ProbabilityTheory
variable {Λ : Type*} [MeasurableSpace Λ] {ρ : Measure Λ} {κ : Kernel Λ Ω}
    {E : Type*} [NormedAddCommGroup E]

theorem average_integrable_iff {u : Ω → E} (h : AEStronglyMeasurable u (κ ∘ₘ ρ)) :
    Integrable u (κ ∘ₘ ρ) ↔
      (∀ᵐ a ∂ρ, Integrable u (κ a)) ∧ Integrable (fun a => ∫ ω, ‖u ω‖ ∂κ a) ρ :=
  ProbabilityTheory.integrable_comp_iff (η:=κ) (κ:=Kernel.const Unit ρ) (a:=()) h

theorem average_integral [NormedSpace ℝ E] {u : Ω → E} (h : Integrable u (κ ∘ₘ ρ)) :
    (∫ ω, u ω ∂κ ∘ₘ ρ) = ∫ a, ∫ ω, u ω ∂κ a ∂ρ :=
  Kernel.integral_comp (η:=κ) (κ:=Kernel.const Unit ρ) (a:=()) h

theorem integral_average_integrable [NormedSpace ℝ E] {u : Ω → E} (h : Integrable u (κ ∘ₘ ρ)) :
    Integrable (fun a => ∫ ω, u ω ∂κ a) ρ :=
  Integrable.integral_comp (η:=κ) (κ:=Kernel.const Unit ρ) (a:=()) h

variable [IsProbabilityMeasure ρ]

theorem average_square (hm : entrywise K)
    (h : ∀ᵐ a ∂ρ, Sector.complete (κ a) K) : square (κ ∘ₘ ρ) K := by
  intro i j
  apply (memLp_two_iff_integrable_sq_norm (hm i j).aestronglyMeasurable).mpr
  have hg : Measurable (fun ω => ‖K ω i j‖ ^ 2) := (hm i j).norm.pow_const 2
  have hv := hg.aestronglyMeasurable (μ:=(κ ∘ₖ Kernel.const Unit ρ) ())
  apply (average_integrable_iff hv).mpr
  constructor
  · filter_upwards [h] with a ha
    exact (memLp_two_iff_integrable_sq_norm (hm i j).aestronglyMeasurable).mp (entries_L2 ha i j)
  · apply (integrable_const (1:ℝ)).mono'
      (hv.norm.integral_kernel_comp (η:=κ) (κ:=Kernel.const Unit ρ) (a:=()))
    filter_upwards [h] with a ha
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [← lp_norm_sq (entries_L2 ha i j),Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (entry_norm ha i j)

theorem average_complete (hm : entrywise K)
    (h : ∀ᵐ a ∂ρ, Sector.complete (κ a) K) : Sector.complete (κ ∘ₘ ρ) K := by
  have hs := average_square hm h
  refine ⟨hm,fun i j => ?_⟩
  have ha := (cross_entries hs hs i j).1
  refine ⟨ha,?_⟩
  rw [average_integral ha]
  calc
    _ = ∫ _ : Λ, (1 : Mat k) i j ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [h] with a hu
      exact (hu.2 i j).2
    _ = _ := by simp

theorem average_paired (hm : entrywise K) (hl : entrywise L)
    (h : ∀ᵐ a ∂ρ, Paired (κ a) K L e) : Paired (κ ∘ₘ ρ) K L e := by
  have hk := average_complete hm (κ:=κ) (h.mono fun _ hu => hu.left)
  have hy := average_complete hl (κ:=κ) (h.mono fun _ hu => hu.right)
  refine ⟨hk,hy,fun i j => ?_⟩
  have hi := (cross_entries (entries_L2 hk) (entries_L2 hy) i j).1
  rw [cross_apply,average_integral hi]
  have hc : (∫ _ : Λ, (1 : Mat k) i j ∂ρ) = (1 : Mat k) i j := by simp
  rw [← hc,← integral_sub (integral_average_integrable hi) (integrable_const _)]
  have hb : ∀ᵐ a ∂ρ, ‖cross (κ a) K L i j - (1 : Mat k) i j‖ ≤ e :=
    h.mono fun _ hu => hu.bound i j
  simpa only [cross_apply,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (f:=fun a => cross (κ a) K L i j - (1 : Mat k) i j) hb)

theorem average_cells {δ c t r : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (h : ∀ᵐ a ∂ρ, Cells δ c (κ a) K L t r) :
    Paired (κ ∘ₘ ρ) K L (dim k ^ 2 * (c*δ*t+r)) := by
  obtain ⟨_,hx⟩ := h.exists
  have hy := hx.paired hc hδ
  exact average_paired hy.left.1 hy.right.1 (h.mono fun _ ha => ha.paired hc hδ)

def refinement_of_clocks {Z : ℕ → Ω → Mat k} {c t : ℝ} {mesh rem : ℕ → ℝ}
    (hc : 0 ≤ c) (hδ : ∀ n, 0 ≤ mesh n)
    (hs : Tendsto mesh atTop (𝓝 0)) (hr : Tendsto rem atTop (𝓝 0))
    (h : ∀ n m, n ≤ m → ∀ᵐ a ∂ρ, Cells (mesh n) c (κ a) (Z m) (Z n) t (rem n)) :
    Refinement (κ ∘ₘ ρ) Z :=
  refinement_of_cross (E:=fun n => dim k ^ 2 * (c*mesh n*t+rem n))
    (by simpa using ((((hs.const_mul c).mul_const t).add hr).const_mul (dim k ^ 2)))
    (fun n m hnm => average_cells hc (hδ n) (h n m hnm))

end Monitoring.Refine
