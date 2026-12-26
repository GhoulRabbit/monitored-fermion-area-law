import BondParityGate
import BondMixedStep

/-! The mixed Euler word has the sitewise symmetry before the limit.
Both the quadratic correction and the random term must be conjugated. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Function
variable {D I Ω : Type*} [Fintype D] [DecidableEq D]
    {p : D → Bool} {v : I → Bool} {e : I} {N A : Operator D}

theorem grade_one (p : D → Bool) : grade p (1 : Operator D) = 1 := by
  change parityUnit p * 1 * parityUnit p = _
  rw [mul_one,squareParity]

theorem Flip.mixed (hn : grade p N = N) (ha : grade p A = character (v e) • A)
    (R b dt : ℝ) (W : Ω → ℝ) :
    Flip p v (fun y => dampedGate N A R b dt W (y e)) := by
  intro y ω
  dsimp only
  simp only [dampedGate,updateOp,noiseDrift,noisePart,map_smul,map_add,grade_one,
    grade_mul,hn,ha,smul_smul,toggled]
  simp only [mul_comm (y e) (character (v e))]

theorem grade_entries (p : D → Bool) (X : Operator D) (a b : D) :
    grade p X a b = (if p a then (1:ℂ) else -1) * X a b *
      (if p b then (1:ℂ) else -1) := by
  change (parityUnit p * X * parityUnit p) a b = _
  rw [parityUnit,mul_diagonal,diagonal_mul]

theorem mass_parity (p : D → Bool) (x : D → ℂ) :
    squareMass (parityUnit p *ᵥ x) = squareMass x := by
  rw [squareMass,squareMass]
  apply Finset.sum_congr rfl
  intro i _
  rw [parityUnit,mulVec_diagonal]
  cases h : p i <;> simp [h]

theorem normCap.grade_bound {b : ℝ} (hp : normCap A b) (p : D → Bool) :
    normCap (grade p A) b := by
  refine ⟨hp.1,fun x => ?_⟩
  change squareMass ((parityUnit p * A * parityUnit p) *ᵥ x) ≤ _
  rw [← mulVec_mulVec,← mulVec_mulVec,mass_parity]
  exact (hp.2 _).trans_eq (by rw [mass_parity])

theorem joint_decomposition {b : ℝ}
    (hp : normCap (N+A) b) (hn : grade p N = N) (ha : grade p A = -A) :
    normCap (N-A) b := by
  have hh := hp.grade_bound p
  rwa [map_add,hn,ha,← sub_eq_add_neg] at hh

end Monitoring.Bond