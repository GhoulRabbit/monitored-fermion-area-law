import RefineRings
import RefineLayers

/-! # Dyadic convergence with arbitrary finite clock schedules -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
open ProbabilityTheory
variable {D : J → Channel k} {Λ : Type} [MeasurableSpace Λ]
    {ρ : Measure Λ} [IsProbabilityMeasure ρ] {κ : Kernel Λ Ω}
    {R : Λ → List (ℝ × Fin k)} {Z : ℕ → Ω → Mat k}

theorem Realizes.replace_ae (h : Realizes ξ K L δ C T r)
    (hx : entrywise X) (hy : entrywise Y) (hX : K =ᵐ[ξ] X) (hY : L =ᵐ[ξ] Y) :
    Realizes ξ X Y δ C T r := by
  obtain ⟨_,_,p,hp,f,hf,hk,hl⟩ := h
  exact ⟨hx,hy,p,hp,f,hf,hk.trans hX,hl.trans hY⟩

/-- W and lamp need not be independent under the Born-weighted law.
This description is for the reference law before weighting. -/
def Sampled (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (R : Λ → List (ℝ × Fin k)) (ρ : Measure Λ) (κ : Kernel Λ Ω)
    (Z : ℕ → Ω → Mat k) : Prop :=
  (∀ n, entrywise (Z n)) ∧ ∀ᵐ a ∂ρ, Ordered 0 T (R a) ∧
    WienerLaw (κ a) W lamp (R a).length T ∧ ∀ n, trajectory D W lamp T (R a) n =ᵐ[κ a] Z n

def stationary_resolution (ht : 0 ≤ T) (hd : Stationary D)
    (h : Sampled D W lamp T R ρ κ Z) : Resolution (κ ∘ₘ ρ) Z where
  C := speed D
  T := T
  mesh := mesh T
  rem := fun _ => 0
  nonneg := mesh_nonneg ht
  small := mesh_small T
  coefficients := tendsto_const_nhds
  records := by
    intro n m hnm
    refine ⟨Λ,inferInstance,ρ,κ,inferInstance,rfl,?_⟩
    filter_upwards [h.2] with a ha
    exact (stationary_realizes hd ht ha.1 ha.2.1 hnm).replace_ae
      (h.1 m) (h.1 n) (ha.2.2 m) (ha.2.2 n)

theorem stationary_limit (ht : 0 ≤ T) (hd : Stationary D)
    (h : Sampled D W lamp T R ρ κ Z) :
    ∃ K : Ω → Mat k, Sector.complete (κ ∘ₘ ρ) K ∧ strong (κ ∘ₘ ρ) Z K :=
  (stationary_resolution ht hd h).limit

end Monitoring.Refine
