import BondMultiCube

/-! Raw monitored channels. A sensor phase can also include
deterministic one-site energies at arbitrary rates. An edge channel
uses its actual matrix, before the complex deformation. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {ends : I → Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {d v d' v' : I → ℝ} {p p' : Fin k → ℝ} {H H' : Occ k}

inductive Pulse (I : Type*) (k : ℕ)
  | detector (i : Fin k) (γ φ θ ψ : ℝ)
  | drift (e : I) (D A : Mat k) (b : ℝ)
  | noise (e : I) (D A : Mat k) (b : ℝ)

namespace Pulse

def valid (ends : I → Occ k) : Pulse I k → Prop
  | .detector _ γ _ _ _ => 0 ≤ γ
  | .drift e D A b | .noise e D A b =>
    supportedPair ends e D A ∧ (D+A)ᴴ = D+A ∧ normCap (D+A) b

def action : Pulse I k → ℝ → (I → ℂ) → ℝ → Mat k
  | .detector i γ φ θ ψ,dt,_,z =>
    twoValues i (localAmplitude γ dt φ z (θ*dt) (-1)) (localAmplitude γ dt φ z (ψ*dt) 1)
  | .drift e D A _,dt,y,_ => spin D A (y e) dt
  | .noise e D A _,_,y,z => spin D A (y e) z

def first : Pulse I k → I → ℝ
  | .drift e _ _ b => atom e b
  | .noise .. | .detector .. => 0

def second : Pulse I k → I → ℝ
  | .noise e _ _ b => atom e (b^2)
  | .drift .. | .detector .. => 0

def exposure : Pulse I k → Fin k → ℝ
  | .detector i γ φ _ _ => atom i (γ * Real.cos φ^2 / 2)
  | .drift .. | .noise .. => 0

omit [DecidableEq I] in
theorem at_zero (F : Pulse I k) (y : I → ℂ) : F.action 0 y 0 = 1 := by
  cases F <;> simp [action,spin,localAmplitude,twoValues,diagonal_one,NormedSpace.exp_zero]

theorem atom_scale {B : Type*} [DecidableEq B] (dt : ℝ) (e : B) (b : ℝ) :
    dt • atom e b = atom e (dt*b) := by
  funext i
  by_cases hi : e = i <;> simp [atom,hi]

theorem unit_action (F : Pulse I k) {dt : ℝ} (hf : F.valid ends) (ht : 0 ≤ dt) :
    Ready ends white (fun y x => F.action dt y (whiteStep dt x))
      (dt • F.first) (dt • F.second) (dt • F.exposure) ∅ := by
  left
  cases F with
  | detector i γ φ θ ψ =>
    rw [first,second,exposure,smul_zero,atom_scale,mul_comm dt]
    exact Program.sensor i hf ht φ (θ*dt) (ψ*dt)
  | drift e D A b =>
    rw [first,second,exposure,atom_scale,smul_zero,smul_zero]
    exact Program.drive hf.1 hf.2.1 hf.2.2 ht
  | noise e D A b =>
    rw [first,second,exposure,atom_scale,smul_zero,smul_zero]
    exact Program.shake hf.1 hf.2.1 hf.2.2 ht

end Pulse

abbrev Channels (I : Type*) (J : Type) (k : ℕ) := J → ℝ → ℝ → Pulse I k

structure Limits (ends : I → Occ k) (F : Channels I J k) (h ν g : ℝ) : Prop where
  valid : ∀ j u v, u < v → (F j u v).valid ends
  drift : ∀ u v, u < v → ∀ e, ∑ j, (F j u v).first e ≤ h
  noise : ∀ u v, u < v → ∀ e, ∑ j, (F j u v).second e ≤ ν
  exposure : ∀ u v, u < v → ∀ i, g ≤ ∑ j, (F j u v).exposure i

end Monitoring.Bond
