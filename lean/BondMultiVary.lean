import BondMultiMeas
import BondMultiLayerLimit
import RefineAveraged

/-! The complete instrument and the positive-order entropy bound
from the raw channels, with all clock, label, and product measures
constructed here. A channel may vary through interval averages. -/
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
    {F : ℕ → Channels I J (m+n)} {D : ℕ → J → Refine.Channel (m+n)}

open Refine

set_option maxHeartbeats 750000 in
theorem raw_averaged_limit (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : T = 1/(2*a)) (hw : WienerInput ξ W T) (hj : Joint W)
    (hf : ∀ r ≤ N, Limits ends (F r) h ν (a-μ))
    (he : ∀ r ≤ N, Readable (F r)) (hd : ∀ r ≤ N, Implements (F r) (D r))
    (hs : ∀ r ≤ N, Averaged (D r)) :
    let ρ := Measure.pi (fun _ : Fin (N+1) => physicalLaw (m+n) J ξ μ T)
    let Z := evolution (fun _ _ => univ)
      (fun j => liftLayer N (fun r => recorded (F r) W T j)) N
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
  have hT : 0 < T := ht.symm ▸ (by positivity : 0 < 1/(2*a))
  let η := fun _ : ℕ => physicalLaw (m+n) J ξ μ T
  let U := fun j r => recorded (F r) W T j
  let A := fun _ _ : ℕ => (univ : Finset I)
  have hg (j r : ℕ) (hr : r ≤ N) : clockLayer ends (η r) (U j r) h ν a :=
    actual_layer ha hμ ht hw (hf r hr) j (recorded_entries (he r hr) hj T j)
  obtain ⟨d⟩ := (hg 0 0 (Nat.zero_le _)).nonempty
  have hc (r : ℕ) (hr : r ≤ N) : Compared (η r) (fun j => stage (A j) (U j) r) :=
    sampled_compared hT.le (hs r hr) (actual_sampled hT.le hw (hd r hr)
      (fun n => recorded_entries (he r hr) hj T n _) μ)
  exact clock_limit (μ:=fun _ => prefixLaw N η d) (η:=fun _ => recordLaw N η)
    (A:=A) (U:=fun j => liftLayer N (U j)) B h2 hh hn ha hm
    (product_compared (A:=A) (U:=U) d hc).refinement (fun j r hr => (hg j r hr).lift N)
    (fun j => product_independent N η d (U j)) (fun _ => prefixLaw_full N η d)

end Monitoring.Bond