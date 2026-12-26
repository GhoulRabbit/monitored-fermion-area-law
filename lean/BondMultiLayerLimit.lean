import BondMultiProductLimit
import RefineProductLayers

/-! The physical moment and the paired schedules are now checked
on just one layer at a time. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {Ω : Type} {I J : Type*} [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {η : ℕ → Measure Ω} [∀ i, SigmaFinite (η i)]
    {ends : I → Occ (m+n)}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

open Refine

set_option maxHeartbeats 750000 in
theorem layer_limit (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : ∀ r ≤ N, Resolution (η r) (fun j => stage (A j) (U j) r))
    (hg : ∀ j r, r ≤ N → clockLayer ends (η r) (U j r) h ν a) :
    let ξ := Measure.pi (fun i : Fin (N+1) => η i.val)
    ∃ K : (Fin (N+1) → Ω) → Mat (m+n), Sector.complete ξ K ∧
      strong ξ (evolution A (fun j => liftLayer N (U j)) N) K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends (Row.paint m n)).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^Row.depth m n ends B i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  obtain ⟨d⟩ := (hg 0 0 (Nat.zero_le _)).nonempty
  exact clock_limit (μ:=fun _ => prefixLaw N η d) (η:=fun _ => recordLaw N η)
    B h2 hh hn ha hm (refinement_of_layers d h0) (fun j r hr => (hg j r hr).lift N)
    (fun j => product_independent N η d (U j)) (fun _ => prefixLaw_full N η d)

end Monitoring.Bond