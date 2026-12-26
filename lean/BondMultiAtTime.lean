import BondMultiTimed

/-! Evaluation at arbitrary nonnegative physical time.  Both the number
of whole slabs and the duration of the initial interval are computed, and
the instruments for the two deterministic discretizations are coupled. -/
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

def countSlabs (a t : ℝ) := ⌊2*a*t⌋₊
def initialSpan (a t : ℝ) := t - (countSlabs a t : ℝ) * (1/(2*a))

theorem count_upper (a t : ℝ) : 2*a*t ≤ (countSlabs a t:ℝ)+1 :=
  (Nat.lt_floor_add_one _).le

theorem span_valid (ha : 0 < a) (ht : 0 ≤ t) :
    0 ≤ initialSpan a t ∧ initialSpan a t ≤ 1/(2*a) ∧
    t = initialSpan a t + (countSlabs a t:ℝ)*(1/(2*a)) := by
  have hd : 0 < 2*a := by positivity
  have hi : (countSlabs a t:ℝ) ≤ 2*a*t := Nat.floor_le (by positivity)
  have hl := count_upper a t
  unfold initialSpan
  rw [← mul_div_assoc,mul_one]
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hd).mpr ?_),?_,by ring⟩
  · rwa [mul_comm]
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hd]
  rwa [mul_comm,add_comm]

abbrev window (k : ℕ) (J Ω : Type) (a t : ℝ) :=
  Sample k J Ω × (Fin (countSlabs a t) → Sample k J Ω)

abbrev timeLaw (k : ℕ) (J : Type) [Fintype J] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (μ a t : ℝ) :=
  intervalLaw (countSlabs a t) k J ξ μ (initialSpan a t) (1/(2*a))

def exponentials (G : J → Device ends) (P : ℕ → J → Device ends)
    (W : ℝ → Ω → ℝ) (a t : ℝ) :=
  joinedWord (countSlabs a t) (expRecord G W (initialSpan a t))
    (fun j r => expRecord (P r) W (1/(2*a)) j)

def eulerSteps (G : J → Device ends) (P : ℕ → J → Device ends)
    (W : ℝ → Ω → ℝ) (a t : ℝ) :=
  joinedWord (countSlabs a t) (eulerRecord G W (initialSpan a t))
    (fun j r => eulerRecord (P r) W (1/(2*a)) j)

set_option maxHeartbeats 800000 in
theorem at_time (G : J → Device ends) (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W)
    (hp : ∀ r < countSlabs a t, Bounds (P r) h ν (a-μ)) :
    let ρ := timeLaw (m+n) J ξ μ a t
    ∃ K : window (m+n) J Ω a t → Mat (m+n), Sector.complete ρ K ∧
      strong ρ (exponentials G P W a t) K ∧ strong ρ (eulerSteps G P W a t) K ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ρ (fun ω => K ω * Y)) ≤
        elapsedCost m n ends B (min α (1/2)) a t := by
  obtain ⟨hs,hs',he⟩ := span_valid ha ht
  exact time_bound G B h2 hh hn ha hm hμ rfl hw hj hp hs hs' he

end Monitoring.Bond
