import Monitoring.SwapGates
import Monitoring.RootConcavity
/-! An ancillary parity bit gives an even purification without losing the entropy bound. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} {k : ℕ}

def flag (p : D → Bool) (M : Matrix D J ℂ) : Matrix D (J × Bool) ℂ :=
  Matrix.of fun a b => if p a = b.2 then M a b.1 else 0

theorem flag_even (M : Matrix (Occ k) J ℂ) :
    evenState Prod.snd (flag labelParity M) := by
  intro a b h
  by_contra he
  exact h (by simp [flag,he])

variable [Fintype J]

theorem flag_gram (p : D → Bool) (M : Matrix D J ℂ) (i j : D) :
    (flag p M * (flag p M)ᴴ) i j = if p i = p j then (M * Mᴴ) i j else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  cases hi : p i <;> cases hj : p j <;>
    simp [flag,hi,hj,Matrix.mul_apply,Fintype.sum_bool]

variable [Fintype D]

theorem flag_weight (p : D → Bool) (M : Matrix D J ℂ) :
    probabilityWeight (flag p M) = probabilityWeight M := by
  simp [probabilityWeight,Matrix.trace,diag_apply,flag_gram]

variable [DecidableEq D]

def parityUnit (p : D → Bool) : Matrix D D ℂ :=
  diagonal fun a => if p a then 1 else -1

theorem parity_iso (p : D → Bool) : (parityUnit p)ᴴ * parityUnit p = 1 := by
  rw [parityUnit,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg diagonal
  funext i
  cases hi : p i <;> simp [Pi.star_apply,hi]

theorem flag_mid (p : D → Bool) (M : Matrix D J ℂ) :
    M * Mᴴ + (parityUnit p * M) * (parityUnit p * M)ᴴ =
    flag p M * (flag p M)ᴴ + flag p M * (flag p M)ᴴ := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (parityUnit p) M Mᴴ]
  ext i j
  simp only [Matrix.add_apply,flag_gram,parityUnit,diagonal_conjTranspose,mul_diagonal,
    diagonal_mul,Pi.star_apply]
  cases hi : p i <;> cases hj : p j <;> simp

theorem flag_increases (p : D → Bool) (M : Matrix D J ℂ) :
    schmidtSum M ≤ schmidtSum (flag p M) := by
  have h := schmidt_midpoint _ _ _ (flag_mid p M)
  rw [schmidt_left_iso _ _ (parity_iso p)] at h
  linarith

variable [DecidableEq J]

def swapCost (M : Matrix (Occ k) J ℂ) :=
  schmidtSum (rotateSites univ (twinned (flag labelParity M)))

theorem arbitrary_swap_value (M : Matrix (Occ k) J ℂ) :
    probabilityWeight M * Real.exp (recordHalf M) ≤ swapCost M := by
  rw [swapCost,← even_swap_value (flag_even M),half_weight,half_weight]
  exact pow_le_pow_left₀ (schmidt_nonneg M) (flag_increases labelParity M) 2

end Monitoring
