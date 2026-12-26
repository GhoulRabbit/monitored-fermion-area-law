import RowGraphLimit
import BondMultiGrid

/-! Only the finitely many layers used by the instrument are
constrained. Capped distance to the cut is calculated by the graph. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {Ω : Type} {I J : Type*} [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {ξ : Measure Ω}
    {ends : I → Occ (m+n)}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

variable {μ η : ℕ → ℕ → Measure Ω}
    [∀ j, IsProbabilityMeasure (μ j 0)] [∀ j m, SFinite (μ j m)] [∀ j m, SFinite (η j m)]

omit [MeasurableSpace Ω] in
theorem series_trunc {D : Type*} [Mul D] {F G : ℕ → Ω → D}
    (h : ∀ j ≤ N, F j = G j) : series F N = series G N := by
  induction N with
  | zero => exact h 0 le_rfl
  | succ N ih =>
    simp only [series,h (N+1) le_rfl,ih (fun j hj => h j (by omega))]

set_option maxHeartbeats 750000 in
theorem circuit_limit (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : Refinement ξ (evolution A U N))
    (hg : ∀ j r, r ≤ N → circuitLayer ends (η j r) (U j r) h ν a)
    (hi : ∀ j, independentLayers (μ j) (η j) (U j) N)
    (hz : ∀ j, μ j (N+1) = ξ) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ (evolution A U N) K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends (Row.paint m n)).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^Row.depth m n ends B i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  let W := fun j r => U j (min r N)
  let ρ := fun j r => η j (min r N)
  have he : evolution A W N = evolution A U N := by
    funext j
    apply series_trunc
    intro r hr
    funext ω
    simp only [stage,W,min_eq_left hr]
  have hi' (j) : independentLayers (μ j) (ρ j) (W j) N := by
    intro r hr
    obtain ⟨f,hf,hk,hq⟩ := hi j r hr
    simp only [ρ,W,min_eq_left hr]
    refine ⟨f,hf,hk,?_⟩
    intro i hi
    rw [min_eq_left (by omega : i ≤ N)]
    exact hq i hi
  have h0' : Refinement ξ (evolution A W N) := he.symm ▸ h0
  have hp (j r : ℕ) : circuitLayer ends (ρ j r) (W j r) h ν a :=
    hg j (min r N) (min_le_right _ _)
  haveI : ∀ j r, SFinite (ρ j r) := fun j r => inferInstanceAs (SFinite (η j (min r N)))
  rw [← he]
  exact circuit_grid h2 hh hn ha hm h0' hp hi' hz (Row.depth_distances m n ends B)

end Monitoring.Bond