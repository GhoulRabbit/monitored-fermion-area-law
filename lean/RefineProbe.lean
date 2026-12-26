import RefineSim
import BondMultiEulerMatrix

/-! # Explicit left-endpoint Itô sums on a clock-free interval.

The same pre-update matrix multiplies every Brownian increment in a
cell. The noise matrix is the interval average chosen by the channel.
The Itô correction uses its square. No eigenbasis occurs in this formula.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ} {rs : List (ℝ × Fin k)}

def itoIncrement (P : Channel k) (u v z : ℝ) : Mat k :=
  ((-(Complex.normSq P.w : ℂ)/2)*((v-u:ℝ):ℂ)) • (P.matrix u v * P.matrix u v) +
  (-Complex.I * P.a * ((v-u:ℝ):ℂ) + P.w * (z:ℂ)) • P.matrix u v

theorem euler_increment (P : Channel k) (u v z : ℝ) : P.euler u v z - 1 = itoIncrement P u v z := by
  rw [Channel.euler_matrix,itoIncrement,add_assoc,add_sub_cancel_left]

omit [MeasurableSpace Ω] in
theorem simSlice_left (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u v : ℝ)
    (ω : Ω) (A : Mat k) :
    simSlice D W u v ω * A - A =
      ∑ j, itoIncrement (D j) u v (W j v ω - W j u ω) * A := by
  simp only [simSlice,euler_increment,add_mul,one_mul,add_sub_cancel_left,Finset.sum_mul]

def leftSum (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (ω : Ω) :
    ℕ → ℝ → ℝ → Mat k → Mat k
  | 0,u,v,A => ∑ j, itoIncrement (D j) u v (W j v ω - W j u ω) * A
  | n+1,u,v,A => leftSum D W ω n u (mid u v) A +
      leftSum D W ω n (mid u v) v (simDyadic D W n u (mid u v) ω * A)

omit [MeasurableSpace Ω] in
theorem simDyadic_left (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (ω : Ω)
    (n : ℕ) (u v : ℝ) (A : Mat k) :
    simDyadic D W n u v ω * A - A = leftSum D W ω n u v A := by
  induction n generalizing u v A with
  | zero => exact simSlice_left D W u v ω A
  | succ n ih =>
    simp only [simDyadic,leftSum,← ih,Matrix.mul_assoc]
    abel


/-- Every summand uses the state immediately before that event. A jump
contributes the exact projection increment, including at repeated times. -/
def recordSum (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (ω : Ω) (n : ℕ) (T : ℝ) : ℕ → ℝ → List (ℝ × Fin k) → Mat k → Mat k
  | _,u,[],A => leftSum D W ω n u T A
  | q,u,(v,i)::l,A =>
      let B := simDyadic D W n u v ω * A
      let P := Bond.jump i (lamp q ω)
      leftSum D W ω n u v A + (P-1)*B + recordSum D W lamp ω n T (q+1) v l (P * B)

omit [MeasurableSpace Ω] in
theorem simRun_left (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (ω : Ω) (n : ℕ) (T : ℝ) (q : ℕ) (u : ℝ) (rs : List (ℝ × Fin k)) (A : Mat k) :
    simRun D W lamp n T q u rs ω * A - A = recordSum D W lamp ω n T q u rs A := by
  induction rs generalizing q u A with
  | nil => exact simDyadic_left D W ω n u T A
  | cons p l ih =>
    obtain ⟨v,i⟩ := p
    simp only [simRun,recordSum,← ih,← simDyadic_left,Matrix.mul_assoc,sub_mul,one_mul]
    abel

omit [MeasurableSpace Ω] in
theorem simTrajectory_left (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (ω : Ω) (T : ℝ) (rs : List (ℝ × Fin k)) (n : ℕ) :
    simTrajectory D W lamp T rs n ω = 1 + recordSum D W lamp ω n T 0 0 rs 1 := by
  rw [simTrajectory,← simRun_left,Matrix.mul_one,add_sub_cancel]


end Monitoring.Refine
