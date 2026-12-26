import BondMultiRead
import BondMultiModel
import BondMultiRates

/-! The physical product limit from the original time-dependent
coefficient functions, with pointwise aggregate rate constraints. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)}
    {P : ℕ → J → Device ends}

open Refine

set_option maxHeartbeats 750000 in
theorem monitored_limit (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : T = 1/(2*a)) (hw : WienerInput ξ W T) (hj : Joint W)
    (hp : ∀ r ≤ N, Bounds (P r) h ν (a-μ)) :
    let ρ := Measure.pi (fun _ : Fin (N+1) => physicalLaw (m+n) J ξ μ T)
    let Z := evolution (fun _ _ => univ)
      (fun j => liftLayer N (fun r => recorded (fun i => (P r i).channel) W T j)) N
    ∃ K : (Fin (N+1) → Sample (m+n) J Ω) → Mat (m+n), Sector.complete ρ K ∧
      strong ρ Z K ∧
      (∀ᵐ ω ∂ρ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends (Row.paint m n)).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ρ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^Row.depth m n ends B i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  exact raw_averaged_limit (F:=fun r i => (P r i).channel) (D:=fun r i => (P r i).spec)
    B h2 hh hn ha hm hμ ht hw hj (fun r hr => (hp r hr).limits)
    (fun r _ => devices_readable _) (fun r _ => devices_implement _)
    (fun r _ => devices_averaged _)

end Monitoring.Bond