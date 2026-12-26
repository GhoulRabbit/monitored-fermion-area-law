import BondMultiCircuit

/-! Unweighted counting measure on the two projective answers.
The odd overlap is zero, so an arbitrary nonnegative exposure may
be charged at an actual ring. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector
open scoped Classical

def zeroLamp (l : Bool) : ℂ := if l then 0 else 1
def oneLamp (l : Bool) : ℂ := if l then 1 else 0

theorem jump_law (p : ℝ) : SiteLaw Measure.count zeroLamp oneLamp p := by
  refine ⟨measurable_of_finite _,measurable_of_finite _,⟨Integrable.of_finite,?_⟩,
    ⟨Integrable.of_finite,?_⟩,⟨Integrable.of_finite,?_⟩⟩
  · simp [integral_count,Fintype.sum_bool,zeroLamp]
  · simp [integral_count,Fintype.sum_bool,oneLamp]
  simp [integral_count,Fintype.sum_bool,oneLamp,zeroLamp,(Real.exp_pos _).le]

variable {k : ℕ} {I : Type*} [DecidableEq I] {ends : I → Occ k}

def jump (i : Fin k) (l : Bool) := twoValues i (zeroLamp l) (oneLamp l)

theorem jump_complete (i : Fin k) : Sector.complete Measure.count (jump i) :=
  (jump_law 0).complete i

theorem Circuit.jump (i : Fin k) (p : ℝ) :
    Circuit ends Measure.count (fun _ => Bond.jump i) 0 0 (atom i p) :=
  .meter i (jump_law p)

end Monitoring.Bond