import RefineEnvelope
import RefineClock

/-! # Coupled convergence survives averaging over clocks

The speed of approximation may vary with the individual clock history.
Uniform mixed entry bounds follow directly from conditional completeness.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open ProbabilityTheory
variable {Z Y' : ℕ → Ω → Mat k} {Λ : Type} [MeasurableSpace Λ]
    {ρ : Measure Λ} [IsProbabilityMeasure ρ] {κ : Kernel Λ Ω}

theorem Compared.complete (h : Compared ξ Z) (n : ℕ) : Sector.complete ξ (Z n) := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp n n le_rfl).right

theorem Compared.diagonal (h : Compared ξ Z) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) (i j : Occ k) :
    Tendsto (fun n => cross ξ (Z (f n)) (Z n) i j) atTop (𝓝 ((1 : Mat k) i j)) := by
  obtain ⟨_,he,hp⟩ := h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp n _ (hf n)).bound i j) he)

theorem Compared.replace_ae (h : Compared ξ Z) (hm : ∀ n, entrywise (Y' n))
    (ha : ∀ n, Z n =ᵐ[ξ] Y' n) : Compared ξ Y' := by
  obtain ⟨E,he,hp⟩ := h
  exact ⟨E,he,fun n m hnm => (hp n m hnm).replace_ae (hm m) (hm n) (ha m) (ha n)⟩

theorem average_compared (h : ∀ᵐ a ∂ρ, Compared (κ a) Z) : Compared (κ ∘ₘ ρ) Z := by
  obtain ⟨a,ha⟩ := h.exists
  have hc (n : ℕ) := average_complete (κ:=κ) (ρ:=ρ) (ha.complete n).1
    (h.mono fun _ hu => hu.complete n)
  refine compared_of_diagonals hc ?_
  intro f hf i j
  let g := fun n a => cross (κ a) (Z (f n)) (Z n) i j
  have hI (n : ℕ) := (cross_entries (entries_L2 (hc (f n))) (entries_L2 (hc n)) i j).1
  have hm (n : ℕ) : AEStronglyMeasurable (g n) ρ :=
    (integral_average_integrable (hI n)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ a ∂ρ, ‖g n a‖ ≤ dim k :=
    h.mono fun _ hu => cross_norm (hu.complete _) (hu.complete _) i j
  have hl : ∀ᵐ a ∂ρ, Tendsto (fun n => g n a) atTop (𝓝 ((1 : Mat k) i j)) :=
    h.mono fun _ hu => hu.diagonal f hf i j
  have he := tendsto_integral_of_dominated_convergence (F:=g)
    (f:=fun _ => (1 : Mat k) i j) (fun _ => dim k) hm (integrable_const _) hb hl
  have hE (n : ℕ) : cross (κ ∘ₘ ρ) (Z (f n)) (Z n) i j = ∫ a, g n a ∂ρ :=
    average_integral (hI n)
  simp_rw [hE]
  simpa using he

end Monitoring.Refine
