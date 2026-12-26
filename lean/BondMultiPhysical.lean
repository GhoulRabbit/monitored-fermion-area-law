import BondMultiIto
import BondMultiShell

/-! Coupled products, simultaneous stochastic sums and the trajectory area law.
One complete instrument works for every finite spectator and every positive
order. No matrix limit, norm error, spatial certificate, or entropy assumption
is required. -/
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

universe u

set_option maxHeartbeats 950000 in
theorem physical_area (G : J → Device ends) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W)
    (hp : ∀ r < countSlabs a t, Bounds (P r) h ν (a-μ)) :
    let ρ := timeLaw (m+n) J ξ μ a t
    ∃ K : window (m+n) J Ω a t → Mat (m+n), Sector.complete ρ K ∧
      strong ρ (exponentials G P W a t) K ∧ strong ρ (eulerSteps G P W a t) K ∧
      strong ρ (itoSums G P W a t) K ∧
      ∀ (R : Type u) [Fintype R] (α : ℝ), 0 < α →
      ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let τ := ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t)
        IsProbabilityMeasure (bornMeasure ρ (fun ω => K ω * Y)) ∧
        expected m n ρ K α Y ≤ graphPrice m n ends β + timeConstant β * τ ∧
        ∀ f : Fin (m+n) → Fin (m+n), Function.Injective f →
          Nearest ends (fun i => (f i).val) →
          expected m n ρ K α Y ≤
            areaConstant β * perimeter m n ends + memoryConstant β * τ := by
  obtain ⟨K,hk,hs,he,hb⟩ := universal_time G h2 hh hn ha hm hμ ht hw hj hp
  refine ⟨K,hk,hs,he,ito_convergence G P ha ht hw hj μ hk.1 hs,?_⟩
  intro U inst α hα Y hy
  have hβ := lt_min hα (by norm_num : (0:ℝ) < 1/2)
  have hb' := hb U α hα Y hy
  refine ⟨hk.probability hy,?_,fun f hf hd => ?_⟩
  · have hl := le_of_tendsto_of_tendsto tendsto_const_nhds
      (at_infinity (ends:=ends) hβ a t) (Filter.Eventually.of_forall hb')
    simpa only [mul_assoc] using hl
  have hl := (hb' (countSlabs a t)).trans
    (elapsed_chain h2 hf hd hβ (min_le_right _ _) (count_upper a t))
  simpa only [mul_assoc] using hl

end Monitoring.Bond
