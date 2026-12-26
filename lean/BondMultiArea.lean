import BondMultiAtTime
import BondMultiDecay

/-! The area law at arbitrary time with explicit constants. Any occupation
order that lists the region first is allowed, with an independent embedding
into the physical chain. The off-cut shell term disappears on every graph
at orders at least one half. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

variable {f : Fin (m+n) → Fin (m+n)}

set_option maxHeartbeats 850000 in
theorem chain_area (G : J → Device ends) (h2 : ∀ e, (ends e).card ≤ 2)
    (hf : Function.Injective f) (hd : Nearest ends (fun i => (f i).val))
    (hg : ∀ v, (incident ends v).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hr : (105/2)*h+(11025/8)*ν ≤ a)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W)
    (hp : ∀ r < countSlabs a t, Bounds (P r) h ν (a-μ)) :
    let ρ := timeLaw (m+n) J ξ μ a t
    ∃ K : window (m+n) J Ω a t → Mat (m+n), Sector.complete ρ K ∧
      strong ρ (exponentials G P W a t) K ∧ strong ρ (eulerSteps G P W a t) K ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ρ (fun ω => K ω * Y)) ≤
          areaConstant β * perimeter m n ends +
          memoryConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t) := by
  obtain ⟨K,hk,hs,he,h⟩ := at_time (R:=R) (x:=105/4) G (countSlabs a t)
    h2 hh hn ha (Or.inr ⟨rfl,hg,hr⟩) hμ ht hw hj hp
  exact ⟨K,hk,hs,he,fun α hα Y hy => (h α hα Y hy).trans
    (elapsed_chain h2 hf hd (lt_min hα (by norm_num)) (min_le_right _ _) (count_upper a t))⟩

set_option maxHeartbeats 850000 in
theorem graph_area (G : J → Device ends) (h2 : ∀ e, (ends e).card ≤ 2)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hg : ∀ v, (incident ends v).card ≤ Δ)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hr : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W)
    (hp : ∀ r < countSlabs a t, Bounds (P r) h ν (a-μ)) :
    let ρ := timeLaw (m+n) J ξ μ a t
    ∃ K : window (m+n) J Ω a t → Mat (m+n), Sector.complete ρ K ∧
      strong ρ (exponentials G P W a t) K ∧ strong ρ (eulerSteps G P W a t) K ∧
      ∀ α : ℝ, 1/2 ≤ α → ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ρ (fun ω => K ω * Y)) ≤
          perimeter m n ends * (1449/100) +
          timeConstant (1/2) * ((m+n:ℕ):ℝ) * exp (-scaleDecay (1/2) a*t) := by
  obtain ⟨K,hk,hs,he,h⟩ := at_time (R:=R) (x:=16*Δ) G 0
    h2 hh hn ha (Or.inl ⟨Δ,rfl,hΔ,hg,hr⟩) hμ ht hw hj hp
  refine ⟨K,hk,hs,he,fun α hα Y hy => ?_⟩
  have h' := h α (by linarith) Y hy
  rw [min_eq_right hα,elapsedCost,spatialCost] at h'
  have h1 : exponent (1/2) = 1 := by norm_num [exponent]
  have hc : Monitoring.coefficient (1/2) = 1 := by
    norm_num [Monitoring.coefficient,prefactor,h1]
  simpa only [hc,h1,one_mul,sub_self,zero_mul,add_zero] using h'

end Monitoring.Bond
