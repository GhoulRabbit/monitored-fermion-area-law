import BondMultiHit
import RefineClock

/-! Averaging a conditional record norm. The inner law can have
infinite total mass. Only the clock distribution is normalized. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier
open scoped Classical
variable {k n : ℕ} {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {η : ℕ → Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {x h ν a : ℝ} {F T : Finset I} {S : Occ k}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}
variable {ℓ : ℝ} {H : Occ k}

open ProbabilityTheory Refine

variable {Λ : Type} [MeasurableSpace Λ] {ρ : Measure Λ} {κ : Kernel Λ Ω}
    {B : ℝ} {X Y : Ω → Twin k J} {A C : Ω → Mat k}

theorem cost_ae (he : entrywise X) (heq : ∀ᵐ ω ∂ξ, X ω = Y ω)
    (h : recordPrice ξ Y B) : recordPrice ξ X B := by
  have hm : (fun ω => schmidtSum (X ω)) =ᵐ[ξ] (fun ω => schmidtSum (Y ω)) :=
    heq.mono fun _ h => congrArg schmidtSum h
  exact ⟨he,h.2.1.congr hm.symm,(integral_congr_ae hm).trans_le h.2.2⟩

theorem complete_ae (he : entrywise A) (heq : ∀ᵐ ω ∂ξ, A ω = C ω)
    (h : Sector.complete ξ C) : Sector.complete ξ A := by
  refine ⟨he,?_⟩
  intro i j
  have hm : (fun ω => ((A ω)ᴴ * A ω) i j) =ᵐ[ξ] (fun ω => ((C ω)ᴴ * C ω) i j) :=
    heq.mono fun _ h => congrArg (fun M : Mat k => (Mᴴ * M) i j) h
  exact ⟨(h.2 i j).1.congr hm.symm,(integral_congr_ae hm).trans (h.2 i j).2⟩

theorem average_norm {f : Λ → ℝ} (he : entrywise X) (hf : Integrable f ρ)
    (h : ∀ᵐ z ∂ρ, recordPrice (κ z) X (f z)) :
    recordPrice (κ ∘ₘ ρ) X (∫ z, f z ∂ρ) := by
  let u := fun ω => schmidtSum (X ω)
  have hm := (measurable_schmidt he).aestronglyMeasurable
    (μ:=(κ ∘ₖ Kernel.const Unit ρ) ())
  have hi : Integrable u (κ ∘ₘ ρ) := by
    apply (average_integrable_iff (ρ:=ρ) (κ:=κ) hm).mpr
    refine ⟨h.mono (fun _ hh => hh.2.1),?_⟩
    apply hf.mono' (hm.norm.integral_kernel_comp (η:=κ) (κ:=Kernel.const Unit ρ) (a:=()))
    filter_upwards [h] with z hz
    simp only [Real.norm_of_nonneg (schmidt_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => schmidt_nonneg _)]
    exact hz.2.2
  refine ⟨he,hi,?_⟩
  rw [average_integral hi]
  exact integral_mono_ae (integral_average_integrable hi) hf (h.mono fun _ hh => hh.2.2)

theorem average_event [IsProbabilityMeasure ρ] {E : Set Λ} (he : entrywise X)
    (hE : MeasurableSet E) (hp : ρ.real E = Real.exp (-ℓ))
    (h : ∀ᵐ z ∂ρ, recordPrice (κ z) X (E.indicator (fun _ => B*Real.exp ℓ) z)) :
    recordPrice (κ ∘ₘ ρ) X B := by
  have hh := average_norm he ((integrable_const _).indicator hE) h
  rw [integral_indicator_const _ hE,hp,smul_eq_mul,mul_left_comm,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,mul_one] at hh
  exact hh

end Monitoring.Bond