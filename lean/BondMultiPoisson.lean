import BondMultiClock
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent site schedules. The no-ring probability for
a subset is computed from the individual waiting-time laws. The
site record may contain arbitrarily many projection times. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier
open scoped Classical
variable {k n : ℕ} {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {η : ℕ → Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {x h ν a : ℝ} {F T : Finset I} {S : Occ k}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}
variable {ℓ : ℝ} {H : Occ k}

open ProbabilityTheory
variable {Λ : Type} [MeasurableSpace Λ] {ρ : Fin k → Measure Λ}
    [∀ i, IsProbabilityMeasure (ρ i)] {E : Fin k → Set Λ}

def ringing (E : Fin k → Set Λ) (z : Fin k → Λ) : Occ k :=
  univ.filter fun i => z i ∉ E i

omit [MeasurableSpace Λ] in
theorem absent_pi (E : Fin k → Set Λ) (S : Occ k) :
    absent (ringing E) S =
      Set.univ.pi (fun i => if i ∈ S then E i else Set.univ) := by
  ext z
  simp [absent,disjoint_left,ringing,Set.mem_pi]

theorem independent_absence (he : ∀ i, MeasurableSet (E i))
    (hρ : ∀ i, (ρ i).real (E i) = Real.exp (-ℓ)) (S : Occ k) :
    MeasurableSet (absent (ringing E) S) ∧
    (Measure.pi ρ).real (absent (ringing E) S) = Real.exp (-(S.card*ℓ)) := by
  rw [absent_pi]
  constructor
  · apply MeasurableSet.univ_pi
    intro i
    split
    · exact he _
    exact MeasurableSet.univ
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have hm (i : Fin k) :
      (ρ i (if i ∈ S then E i else Set.univ)).toReal =
      if i ∈ S then Real.exp (-ℓ) else 1 := by
    by_cases hi : i ∈ S
    · rw [if_pos hi,if_pos hi]
      exact hρ i
    simp [hi]
  simp only [hm]
  rw [← prod_filter]
  have hs : univ.filter (fun i => i ∈ S) = S := by ext; simp
  rw [hs,prod_const,← Real.exp_nat_mul,mul_neg]

variable {κ : Kernel (Fin k → Λ) Ω} {L : (Fin k → Λ) → (I → ℂ) → Ω → Mat k}
    {clock : Ω → Fin k → Λ} {m : ℝ}

theorem independent_clocks (he : ∀ i, MeasurableSet (E i))
    (hρ : ∀ i, (ρ i).real (E i) = Real.exp (-m*(1/(2*a))))
    (hk : ∀ z, SFinite (κ z)) (hx : ξ = κ ∘ₘ Measure.pi ρ)
    (hc : ∀ z, ∀ᵐ ω ∂κ z, clock ω = z)
    (hm : ∀ y, entrywise (K y)) (hu : ∀ y ω, K y ω = L (clock ω) y ω)
    (hp : ∀ z, schedule ends (κ z) (L z) (ringing E z) h ν a (m*(1/(2*a)))) :
    clockLayer ends ξ K h ν a := by
  refine ⟨hm,Fin k → Λ,inferInstance,Measure.pi ρ,κ,clock,ringing E,m*(1/(2*a)),L,
    inferInstance,hk,hx,hc,hu,?_,hp⟩
  exact independent_absence he (fun i => by rw [hρ,neg_mul])

end Monitoring.Bond