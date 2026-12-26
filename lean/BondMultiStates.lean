import BondMultiDensity

/-! The area law directly on all positive trace-one density matrices.
The graph and chain statements hold for the same instrument. -/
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

open scoped ComplexOrder
set_option maxHeartbeats 1000000 in
theorem density_area (G : J → Device ends) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W)
    (hp : ∀ r < countSlabs a t, Bounds (P r) h ν (a-μ)) :
    let η := timeLaw (m+n) J ξ μ a t
    ∃ K : window (m+n) J Ω a t → Mat (m+n), Sector.complete η K ∧
      strong η (exponentials G P W a t) K ∧ strong η (itoSums G P W a t) K ∧
      ∀ (ρ : Mat (m+n)) (hρ : ρ.PosSemidef), ρ.trace = 1 →
        IsProbabilityMeasure (stateLaw η K ρ) ∧
        ∀ α : ℝ, 0 < α →
        let β := min α (1/2)
        let τ := ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t)
        let H := ∫ ω, densityEntropy m n α (K ω) hρ ∂stateLaw η K ρ
        H ≤ graphPrice m n ends β + timeConstant β * τ ∧
        ∀ f : Fin (m+n) → Fin (m+n), Function.Injective f →
          Nearest ends (fun i => (f i).val) →
          H ≤ areaConstant β * perimeter m n ends + memoryConstant β * τ := by
  obtain ⟨K,hk,hs,_,hi,hb⟩ := physical_area G h2 hh hn ha hm hμ ht hw hj hp
  refine ⟨K,hk,hs,hi,?_⟩
  intro ρ hρ htr
  have hy : probabilityWeight hρ.sqrt = 1 := by
    rw [probabilityWeight,root_input hρ,htr,Complex.one_re]
  rw [stateLaw_eq _ _ hρ]
  refine ⟨hk.probability hy,?_⟩
  intro α hα
  simp only [densityEntropy_eq]
  exact (hb (Occ (m+n)) α hα _ hy).2

end Monitoring.Bond
