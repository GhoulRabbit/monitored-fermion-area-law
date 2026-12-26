import BondRoute

/-! Transfer to the physical limiting instrument with no prescribed
two-copy expansion, no supplied search tree and no assumed identities
for the unmarked exterior sums. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier
open scoped Classical
variable {I Ω J C H P : Type*} [DecidableEq C] [DecidableEq I]
    [DecidableEq H] [DecidableEq P] [Fintype I] [Fintype H] [Inhabited H]
    [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    {d : ℕ → ℕ} {m n N : ℕ} [NeZero (m+n)] {x h ν a : ℝ} {ξ : Measure Ω}
    {ends : I → Occ (m+n)} {paint : Fin (m+n) → Bool} {order : List (Fin (m+n))}
    {A : ℕ → ℕ → Finset I} {U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)}

def evolution (A : ℕ → ℕ → Finset I) (U : ℕ → ℕ → (I → ℂ) → Ω → Mat (m+n)) (N j : ℕ) :=
  series (stage (A j) (U j)) N

set_option maxHeartbeats 650000 in
theorem physical_grid (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (h0 : Refinement ξ (evolution A U N))
    (hc : ∀ j, Sector.complete ξ (evolution A U N j)) (hw : words ξ (evolution A U N))
    (hl : order.Nodup) (hall : order.toFinset = univ)
    (hf : ∀ j r i, Flip (atSite i) (fun e => decide (i ∈ ends e)) (U j r))
    (layers : ∀ j, linked J (A j) N order ξ x h ν a h2 (hf j))
    (rows : ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
      ∀ j, RowsData C I (Fin (m+n)) H P ends paint d m n (N+1) x h ν a ξ
        (fun ω => evolution A U N j ω * Y)) :
    ∃ K : Ω → Mat (m+n), Sector.complete ξ K ∧ strong ξ (evolution A U N) K ∧
      (∀ᵐ ω ∂ξ, rowsOf (K ω) ∈ closure (admits chainMajorana)) ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) J ℂ, probabilityWeight Y = 1 →
        let β := min α (1/2)
        let r := exp (-((N+1:ℕ):ℝ)*signedScale/6)
        let b := (boundaryEdges ends paint).card * (1449/100 : ℝ)
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ξ (fun ω => K ω * Y)) ≤
          Monitoring.coefficient β * graphBound (range m) (exponent β) (signedDiscount^(N+1)) b
            (fun i => signedDiscount^d i) +
          ((9:ℝ)^β * prefactor β + 8) * ((m+n:ℕ):ℝ) * r^β := by
  exact Frontier.instrument (M:=N+1) (order:=order) h2 hh hn ha hm h0 hc hw
    (fun j => components J ends (A j) (U j) N order)
    (fun j => columnData J (A j) N order (hf j)) hl hall
    (fun j => (layers j).routed) rows

end Monitoring.Bond
