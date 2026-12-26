import BondMultiMeter
import BondMultiJump

/-! A circuit at fixed clock times. Its primitives specify only
physical matrices, time intervals, Gaussian coordinates, and
counted binary labels. A hit is recorded once for a site even
when several projection times occur there. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I]

inductive Program (ends : I → Occ k) :
    {Ω : Type} → [MeasurableSpace Ω] → Measure Ω →
    ((I → ℂ) → Ω → Mat k) → (I → ℝ) → (I → ℝ) → (Fin k → ℝ) → Occ k → Prop
  | sensor {γ dt : ℝ} (i : Fin k) (hg : 0 ≤ γ) (ht : 0 ≤ dt) (φ θ ψ : ℝ) :
      Program ends white (fun _ w => twoValues i (meter γ dt φ θ (-1) w) (meter γ dt φ ψ 1 w))
        0 0 (atom i ((γ*Real.cos φ^2/2)*dt)) ∅
  | projection (i : Fin k) :
      Program ends Measure.count (fun _ => jump i) 0 0 0 {i}
  | drive {D A : Mat k} {e : I} {b dt : ℝ} (hg : supportedPair ends e D A)
      (h : (D+A)ᴴ = D+A) (hp : normCap (D+A) b) (ht : 0 ≤ dt) :
      Program ends white (spindle D A e (fun _ => dt)) (atom e (dt*b)) 0 0 ∅
  | shake {D A : Mat k} {e : I} {b dt : ℝ} (hg : supportedPair ends e D A)
      (h : (D+A)ᴴ = D+A) (hp : normCap (D+A) b) (ht : 0 ≤ dt) :
      Program ends white (spindle D A e (whiteStep dt)) 0 (atom e (dt*b^2)) 0 ∅
  | fresh {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
      {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
      {d₁ d₂ v₁ v₂ : I → ℝ} {p₁ p₂ : Fin k → ℝ} {H₁ H₂ : Occ k}
      (hK : Program ends ξ K d₁ v₁ p₁ H₁) (hL : Program ends η L d₂ v₂ p₂ H₂) :
      Program ends (ξ.prod η) (fun y v => L y v.2 * K y v.1)
        (d₂+d₁) (v₂+v₁) (p₂+p₁) (H₁ ∪ H₂)
  | pull {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} {K : (I → ℂ) → Ω → Mat k}
      {d v : I → ℝ} {p : Fin k → ℝ} {H : Occ k} {f : Λ → Ω}
      (hK : Program ends ξ K d v p H) (hf : MeasurePreserving f η ξ) :
      Program ends η (fun y w => K y (f w)) d v p H

variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {d v : I → ℝ} {p : Fin k → ℝ} {H : Occ k} {h ν a : ℝ}

theorem Program.circuit (hk : Program ends ξ K d v p H) (t : ℝ) (ht : 0 ≤ t) :
    ∃ p', Circuit ends ξ K d v p' ∧ ∀ i, p i + (if i ∈ H then t else 0) ≤ p' i := by
  induction hk with
  | sensor i hg hdt φ θ ψ =>
    exact ⟨_,Circuit.gaussian i hg hdt φ θ ψ,by simp⟩
  | projection i =>
    refine ⟨_,Circuit.jump i t,?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp [atom]
    simp [atom,hj,Ne.symm hj]
  | drive hg h hp hdt => exact ⟨_,Circuit.drive hg h hp hdt,by simp⟩
  | shake hg h hp hdt => exact ⟨_,Circuit.shake hg h hp hdt,by simp⟩
  | @fresh Ω Λ _ _ ξ η _ _ K L d₁ d₂ v₁ v₂ p₁ p₂ H₁ H₂ _ _ ih il =>
    obtain ⟨a,ha,h₁⟩ := ih
    obtain ⟨b,hb,h₂⟩ := il
    refine ⟨_,ha.fresh hb,?_⟩
    intro i
    have h1 := h₁ i
    have h2 := h₂ i
    by_cases h3 : i ∈ H₁ <;> by_cases h4 : i ∈ H₂ <;>
      simp only [Pi.add_apply,mem_union,h3,h4,or_true,or_false,if_true,if_false] at h1 h2 ⊢ <;>
      linarith
  | pull _ hf ih =>
    obtain ⟨p',hp,he⟩ := ih
    exact ⟨p',hp.pull hf,he⟩

def schedule (ends : I → Occ k) (ξ : Measure Ω) (K : (I → ℂ) → Ω → Mat k)
    (H : Occ k) (h ν a ℓ : ℝ) :=
  ∃ d v p, Program ends ξ K d v p H ∧
    (∀ e, d e ≤ h*(1/(2*a))) ∧ (∀ e, v e ≤ ν*(1/(2*a))) ∧
    ∀ i, a*(1/(2*a)) - ℓ ≤ p i

end Monitoring.Bond