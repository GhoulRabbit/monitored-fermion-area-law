import BondMultiTrajectory

/-! Evaluate the analytic family at the physical edge switches.
A single spectral identification for each local pulse suffices. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {ends : I → Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {d v d' v' : I → ℝ} {p p' : Fin k → ℝ} {H H' : Occ k}
variable {F : Channels I J k} {h ν g u r T : ℝ} {q n : ℕ}
    {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}

variable {D : J → Channel k}

def Implements (F : Channels I J k) (D : J → Channel k) : Prop :=
  ∀ j u r, u ≤ r → ∀ z, (F j u r).action (r-u) 1 z = (D j).pulse u r z

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem Implements.split (hd : Implements F D) (hu : u ≤ r) (n : ℕ) (ω : Ω) :
    splitStep F W n u r 1 ω = dyadic D W n u r ω := by
  induction n generalizing u r with
  | zero =>
    rw [splitStep,dyadic]
    apply word_point
    intro j _
    exact hd j _ _ hu _
  | succ n ih =>
    simp only [splitStep,dyadic,ih (show mid u r ≤ r by unfold mid; linarith),
      ih (show u ≤ mid u r by unfold mid; linarith)]

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem Implements.run (hd : Implements F D) (hu : u ≤ T)
    {l : List (ℝ × Fin k)} (hl : Ordered u T l)
    (lamp : ℕ → Ω → Bool) (q n : ℕ) (ω : Ω) :
    splitRun F W lamp n T q u l 1 ω = Refine.run D W lamp n T q u l ω := by
  induction l generalizing u q with
  | nil => exact hd.split hu n ω
  | cons a l ih =>
    obtain ⟨r,i⟩ := a
    obtain ⟨hur,hr,hL⟩ := hl.tail
    simp only [splitRun,Refine.run,hd.split hur,ih hr hL]

omit [MeasurableSpace Ω] in
theorem Implements.physical [Fintype I] (hd : Implements F D) (ht : 0 ≤ T)
    {l : List (ℝ × Fin k)} (hl : Ordered 0 T l)
    (lamp : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    switched F W lamp T l n (activate univ) ω = trajectory D W lamp T l n ω := by
  have he : (activate (univ : Finset I)) = 1 := by ext; simp [activate]
  rw [he]
  exact hd.run ht hl lamp 0 n ω

end Monitoring.Bond
