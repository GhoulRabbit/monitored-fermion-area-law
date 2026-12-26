import TwistSchedule

/-! A physical isolated site after any earlier insertions. The two
copies use the same measured amplitude, including the jump outcomes. -/
noncomputable section
namespace Monitoring.Twist
universe v₀
open Matrix Finset MeasureTheory Real
open scoped Kronecker symmDiff
variable {k : ℕ} {J C : Type*} [DecidableEq J] [Fintype J] [DecidableEq C]

def bit (J : Type*) (i : Fin k) (z : Occ k × J) : Bool := decide (i ∈ z.1)

omit [Fintype J] in
theorem bit_readout (i : Fin k) (u v : ℂ) :
    readout (bit J i) u v = outcome J i u v := by
  simp [readout,bit,outcome,response]

omit [Fintype J] [DecidableEq J] in
theorem odd_block {i : Fin k} {X : Twin k J} (h : oddAt i X) :
    parityBlock (bit J i) true X = X := by
  ext x y
  by_cases e : X x y = 0
  · simp [parityBlock,e]
  have h' := h x y e
  by_cases hx : i ∈ x.1 <;> by_cases hy : i ∈ y.1 <;>
    simp [parityBlock,bit,mem_symmDiff,hx,hy] at h' ⊢

def sitePair (J : Type*) [DecidableEq J] (i : Fin k) (u v : ℂ) : DoubleOp (Occ k × J) :=
  outcome J i u v ⊗ₖ outcome J i u v

variable {Λ : Type v₀} [MeasurableSpace Λ] {η : Measure Λ}
    {γ τ φ μ : ℝ} {E : Set Λ} {u v : Λ → ℂ}

omit [Fintype J] in
theorem site_entries (i : Fin k) (hu : Measurable u) (hv : Measurable v) :
    entrywise (fun y => sitePair J i (u y) (v y)) := by
  have h : entrywise (fun y => outcome J i (u y) (v y)) := by
    intro a b
    by_cases he : a = b
    · subst b
      by_cases hi : i ∈ a.1
      · simpa [outcome,response,hi] using hv
      · simpa [outcome,response,hi] using hu
    · simp [outcome,diagonal_apply_ne _ he,measurable_const]
  intro a b
  simp only [sitePair,kronecker_apply]
  exact (h _ _).mul (h _ _)

theorem site_price (i : Fin k) (hu : Measurable u) (hv : Measurable v)
    (hE : MeasurableSet E) (hμ : η.real E = exp (-μ*τ))
    (hn : ∀ y ∈ E, ∃ r θ ψ : ℝ, u y = localAmplitude γ τ φ r θ (-1) ∧
      v y = localAmplitude γ τ φ r ψ 1)
    (hr : ∀ y ∉ E, u y * v y = 0)
    (X : Twin k J) (h : oddAt i X) :
    recordPrice η (fun y => applyTwin (sitePair J i (u y) (v y)) X)
      (exp (-(μ + γ * cos φ ^ 2 / 2) * τ) * schmidtSum X) := by
  have p := twin_odd_price (bit J i) hu hv hE hμ hn hr X
  simpa only [odd_block h,bit_readout,sitePair] using p

variable {Ω : Type v₀} [MeasurableSpace Ω] {ξ : Measure Ω} [SFinite ξ] [SFinite η]
    {L : List C} {cut R : C → Occ k} {t : Finset C} {b : ℝ}
    {Z : Ω → Twin k J}

set_option maxHeartbeats 450000 in
theorem Schedule.isolated (p : Schedule J L cut ξ Z R t b)
    (i : Fin k) (ho : ∀ ω, oddAt i (Z ω))
    (hu : Measurable u) (hv : Measurable v)
    (hE : MeasurableSet E) (hμ : η.real E = exp (-μ*τ))
    (hn : ∀ y ∈ E, ∃ r θ ψ : ℝ, u y = localAmplitude γ τ φ r θ (-1) ∧
      v y = localAmplitude γ τ φ r ψ 1)
    (hr : ∀ y ∉ E, u y * v y = 0) :
    Schedule J L cut (ξ.prod η) (fun q =>
      applyTwin (sitePair J i (u q.2) (v q.2)) (Z q.1)) R t
      (exp (-(μ + γ * cos φ ^ 2 / 2) * τ) * b) := by
  have hd : ∀ ω, oddOn {i} (Z ω) := by simpa [oddOn] using ho
  let A := fun y => sitePair J i (u y) (v y)
  have he (y : Λ) (c : C) (_ : c ∈ t) :
      travels (regionG J (R c)) (regionG J (R c)) (A y) :=
    (outcome_conservation (J:=J) i (u y) (v y) (R c)).symm.eq
  have h := Schedule.next (R:=R) (t:=∅) (η:=η) (A:=A)
    (a:=exp (-(μ + γ * cos φ ^ 2 / 2) * τ)) p (empty_subset _) (by simp)
    (by simp) {i} hd (exp_pos _).le (site_entries (J:=J) i hu hv)
    (fun X hx => site_price i hu hv hE hμ hn hr X (hx i (mem_singleton_self _)))
    he (by simp)
  rw [empty_union] at h
  exact h

end Monitoring.Twist
