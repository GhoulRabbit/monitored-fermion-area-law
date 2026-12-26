import TwistFamilies
import InstrumentTwin
import RecordSpectator

/-! At zero time the trace bound follows from completeness alone.
A spectator on each copy is allowed, with no assumption on its dimension. -/
noncomputable section
namespace Monitoring
open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

theorem recordedBound.vector {D F Ω : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype F]
    {ξ : Measure Ω} {K : Ω → Matrix F D ℂ} {a : ℝ} (h : recordedBound ξ K a) :
    vectorBound ξ K a := by
  refine ⟨h.1,?_⟩
  intro v
  let V : Matrix D Unit ℂ := Matrix.of fun i _ => v i
  have hh := h.2 _ (posSemidef_self_mul_conjTranspose V)
  have he : mass K (V * Vᴴ) = fun ω => squareMass (K ω *ᵥ v) := by
    funext ω
    rw [mass,measured_columns]
    simp [V]
  rw [he,mass_columns] at hh
  simpa only [Fintype.sum_unique,V,of_apply] using hh

namespace Twist
open Frame Clip Sector
variable {k : ℕ} {J Ω : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]
    {ξ : Measure Ω} {K : Ω → Mat k} {X Y : Matrix (Occ k) J ℂ}

def flat (X : Matrix (Occ k) J ℂ) : Matrix (Occ k × J) Unit ℂ :=
  Matrix.of fun i _ => X i.1 i.2

omit [DecidableEq J] in
theorem flat_unit (h : probabilityWeight X = 1) : (flat X)ᴴ * flat X = 1 := by
  have ht : ((flat X)ᴴ * flat X).trace.re = 1 := by
    rw [trace_mul_comm,mass_columns,Fintype.sum_unique,space_columns]
    simpa [flat,probabilityWeight,mass_columns] using h
  have hi := (Complex.nonneg_iff.mp (positive_trace (posSemidef_conjTranspose_mul_self
    (flat X)))).2
  have he : ((flat X)ᴴ * flat X).trace = 1 := Complex.ext ht hi.symm
  ext i j
  cases i
  cases j
  simpa [Matrix.trace] using he

theorem join_unit (hx : probabilityWeight X = 1) (hy : probabilityWeight Y = 1) :
    schmidtSum (join X Y) = 1 := by
  have hj : join X Y = flat X * (flat Y)ᵀ := by
    ext i j
    simp [join,flat,Matrix.mul_apply]
  have ht : (flat Y)ᵀ * ((flat Y)ᵀ)ᴴ = 1 := by
    rw [adj_transpose,← transpose_mul,flat_unit hy,transpose_one]
  have hg : join X Y * (join X Y)ᴴ = flat X * (flat X)ᴴ := by
    rw [hj,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (flat X),
      ht,Matrix.mul_one]
  have he : leftRoot (join X Y) = flat X * (flat X)ᴴ := by
    symm
    apply (posSemidef_self_mul_conjTranspose (flat X)).eq_sqrt_of_sq_eq
      (posSemidef_self_mul_conjTranspose _)
    rw [hg,pow_two,← Matrix.mul_assoc,Matrix.mul_assoc (flat X),flat_unit hx,Matrix.mul_one]
  rw [schmidtSum,he,trace_mul_comm,flat_unit hx]
  simp

omit [Fintype J] [DecidableEq J] in
theorem at_zero (l : List (Fin k)) (Z : Twin k J) : boost 0 l Z = Z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [boost,ih]
    ext a b
    simp [boostSite,hyperbolicGate]

theorem cost_zero (h : Sector.complete ξ K) (l : List (Fin k)) : realCost ξ K J l 0 1 := by
  intro X Y hx hy
  have hv : vectorBound ξ (fun ω => onFirst J (K ω)) 1 := h.bound.vector.spectator
  have hh := instrument_twin hv (join X Y)
  change Integrable (fun ω => schmidtSum (applyTwin (pairOp J (K ω)) (join X Y))) ξ ∧
    (∫ ω, schmidtSum (applyTwin (pairOp J (K ω)) (join X Y)) ∂ξ) ≤ 1 * schmidtSum (join X Y) at hh
  simpa only [pairOp_join,at_zero,join_unit hx hy,one_mul] using hh

end Twist
end Monitoring
