import BondMultiProgram
import RefineDyadic

/-! Admit an empty prefix before the first channel or projection.
It carries a probability law and has the identity matrix. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {ends : I → Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {d v d' v' : I → ℝ} {p p' : Fin k → ℝ} {H H' : Occ k}

def Ready (ends : I → Occ k) (ξ : Measure Ω) (K : (I → ℂ) → Ω → Mat k)
    (d v : I → ℝ) (p : Fin k → ℝ) (H : Occ k) :=
  Program ends ξ K d v p H ∨
  IsProbabilityMeasure ξ ∧ K = (fun _ _ => 1) ∧ d = 0 ∧ v = 0 ∧ p = 0 ∧ H = ∅

theorem Ready.idle (ends : I → Occ k) (ξ : Measure Ω) [IsProbabilityMeasure ξ] :
    Ready ends ξ (fun _ _ => 1) 0 0 0 ∅ :=
  Or.inr ⟨inferInstance,rfl,rfl,rfl,rfl,rfl⟩

theorem Ready.pull (hk : Ready ends ξ K d v p H) {f : Λ → Ω}
    (hf : MeasurePreserving f η ξ) :
    Ready ends η (fun y ω => K y (f ω)) d v p H := by
  rcases hk with hk|⟨hξ,rfl,rfl,rfl,rfl,rfl⟩
  · exact Or.inl (hk.pull hf)
  haveI : IsProbabilityMeasure η := ⟨by
    simpa using (hf.measure_preimage MeasurableSet.univ.nullMeasurableSet)⟩
  exact Ready.idle _ _

theorem Ready.fresh [SFinite ξ] [SFinite η] (hk : Ready ends ξ K d v p H)
    (hl : Ready ends η L d' v' p' H') :
    Ready ends (ξ.prod η) (fun y ω => L y ω.2 * K y ω.1)
      (d'+d) (v'+v) (p'+p) (H ∪ H') := by
  rcases hk with hk|⟨hξ,rfl,rfl,rfl,rfl,rfl⟩
  · rcases hl with hl|⟨hη,rfl,rfl,rfl,rfl,rfl⟩
    · exact Or.inl (hk.fresh hl)
    simpa only [Matrix.one_mul,zero_add,union_empty] using
      (show Ready ends (ξ.prod η) (fun y ω => K y ω.1) d v p H from
        Or.inl (hk.pull (fst_law ξ η)))
  simpa only [Matrix.mul_one,add_zero,empty_union] using hl.pull (snd_law ξ η)

theorem Ready.program [NeZero k] (hk : Ready ends ξ K d v p H)
    (hf : H = ∅ → ∃ f : Ω → ℝ, MeasurePreserving f ξ white) :
    Program ends ξ K d v p H := by
  rcases hk with hk|⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · exact hk
  obtain ⟨f,hf⟩ := hf rfl
  have hp := (Program.sensor (ends:=ends) (0 : Fin k)
    (γ:=0) (dt:=0) le_rfl le_rfl 0 0 0).pull hf
  have hz : atom (0 : Fin k) 0 = 0 := by ext; simp [atom]
  simpa [meter,localAmplitude,whiteStep,twoValues,hz,diagonal_one] using hp

end Monitoring.Bond
