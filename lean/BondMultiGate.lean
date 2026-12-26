import BondMultiRotate
import BondMultiKinetic

/-! The cost on an edge is charged only when that edge belongs
to the contour. All other edges are evaluated at physical switches,
and incur exactly zero logarithmic cost. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier Function
open scoped Classical Kronecker symmDiff
variable {I Ω Λ J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {F T : Finset I} {S : Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {R c p d q : ℝ}
variable [MeasurableSpace Ω] [MeasurableSpace Λ] {ξ : Measure Ω} {η : Measure Λ}
    {d₁ d₂ : I → ℝ} {p₁ p₂ : Fin k → ℝ}

variable {e : I} {D A : Mat k} {w : Ω → ℝ}

def supportedPair (ends : I → Occ k) (e : I) (D A : Mat k) : Prop :=
  ∃ (n : ℕ) (z : Fin n → ℂ) (i j : Fin n → Mode k),
    (∀ t, (i t).1 ≠ (j t).1 → ends e = {(i t).1,(j t).1}) ∧
    ∀ y : ℂ, D + y • A = ∑ t, (if (i t).1 = (j t).1 then z t else y*z t) •
      (chainMajorana (i t) * chainMajorana (j t))

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem supportedPair.gates (h : supportedPair ends e D A) (w : Ω → ℝ) :
    Bond.gates ends (spindle D A e w) := by
  obtain ⟨n,z,i,j,hg,he⟩ := h
  intro ω
  let d := -Complex.I * (w ω:ℂ)
  let G := fun y => Frame.Step.fixed (spindle D A e w y ω)
  refine ⟨[G],?_,?_⟩
  · intro g hh
    rw [List.mem_singleton] at hh
    subst g
    refine Or.inr ⟨n,fun t y => d * (if (i t).1 = (j t).1 then z t else y e*z t),i,j,?_,?_⟩
    · intro t
      by_cases ht : (i t).1 = (j t).1
      · exact Or.inl ⟨ht,d*z t,by simp [ht]⟩
      refine Or.inr ⟨ht,e,hg t ht,d*z t,?_⟩
      intro y
      simp only [if_neg ht]
      ring
    intro y
    simp only [G,spindle,spin,he,Finset.smul_sum,smul_smul,d]
  intro y
  simp [G,runWord,Frame.Step.run]

theorem spindle_analytic (hw : Measurable w)
    (hc : ∀ y : I → ℂ, ‖y e‖ ≤ R → vectorBound ξ (spindle D A e w y) (Real.exp c))
    (he : e ∈ F) : AnalyticBlock ξ F.toList R (spindle D A e w) c := by
  refine ⟨spindle_entries D A e hw,?_,?_,fun y hy => hc y (hy _ (mem_toList.mpr he))⟩
  · intro i _ y a b
    have hm : Measurable (fun p : ℂ × Ω => (update y i p.1 e,w p.2)) :=
      ((diff_coordinate y i e).continuous.measurable.comp measurable_fst).prodMk
        (hw.comp measurable_snd)
    simpa only [Function.comp_def,spindle] using (spin_continuous D A a b).measurable.comp hm
  intro i _ y ω a b
  exact spin_entire (diff_coordinate y i e) D A (w ω) a b

theorem spindle_net [IsProbabilityMeasure ξ] (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hg : supportedPair ends e D A) (hw : Measurable w)
    (hc : ∀ y : I → ℂ, ‖y e‖ ≤ R → vectorBound ξ (spindle D A e w y) (Real.exp c)) :
    Net J ends R ξ (spindle D A e w) (atom e c) 0 := by
  refine ⟨hg.gates w,spindle_entries D A e hw,spindle_complete hd ha _ hw,?_⟩
  intro F T S _
  simp only [atom_sum,Pi.zero_apply,sum_const_zero]
  apply flow_zero
  by_cases he : e ∈ F
  · have heq : (fun y => spindle D A e w (clamp F T y)) = spindle D A e w := by
      funext y ω
      simp [spindle,clamp,he]
    rw [heq,if_pos he]
    exact spindle_analytic hw hc he
  have heq : (fun y => spindle D A e w (clamp F T y)) =
      (fun _ => spindle D A e w (activate T)) := by
    funext y ω
    simp [spindle,clamp,he]
  rw [heq,if_neg he]
  exact AnalyticBlock.fixed (spindle_complete (ξ:=ξ) hd ha e hw T).bound.vector

variable {b dt : ℝ}

theorem supportedPair.drive (hg : supportedPair ends e D A) (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (ht : 0 ≤ dt) (R : ℝ) :
    Net J ends R white (spindle D A e (fun _ => dt)) (atom e (dt*(2*R*b))) 0 := by
  refine spindle_net hd ha hg measurable_const ?_
  intro y hy
  refine ⟨spindle_entries _ _ _ measurable_const _,?_⟩
  intro x
  simp only [spindle,spin_orbit]
  exact ⟨integrable_const _,by simpa using drive_mass ht hd ha hp hm hy x⟩

theorem supportedPair.shake (hg : supportedPair ends e D A) (hd : Dᴴ = D) (ha : Aᴴ = A)
    (hp : normCap (D+A) b) (hm : normCap (D-A) b) (ht : 0 ≤ dt) (R : ℝ) :
    Net J ends R white (spindle D A e (whiteStep dt)) (atom e (dt*(2*(R^2+1/4)*b^2))) 0 := by
  have hw : Measurable (whiteStep dt) := by unfold whiteStep; fun_prop
  refine spindle_net hd ha hg hw ?_
  intro y hy
  refine ⟨spindle_entries _ _ _ hw _,?_⟩
  intro x
  simp only [spindle,spin_orbit]
  exact shake_mass ht hd ha hp hm hy x

end Monitoring.Bond