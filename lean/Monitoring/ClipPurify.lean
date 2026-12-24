import Monitoring.ClipSplit
import Monitoring.Tilt

/-! Put the auxiliary purification vector on the far side of the cut.
Different occupations can have nonorthogonal auxiliary vectors. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J E ι : Type*} [Fintype D] [Fintype J] [Fintype E] [Fintype ι]
  [DecidableEq D] {b : ℝ}

def weight (v : E → ℂ) := ∑ j, ‖v j‖ ^ 2

theorem weight_nn (v : E → ℂ) : 0 ≤ weight v :=
  sum_nonneg fun _ _ => sq_nonneg _

def extend (M : Matrix D J ℂ) (v : E → ℂ) : Matrix D (J × E) ℂ :=
  Matrix.of fun i j => M i j.1 * v j.2

omit [Fintype D] [DecidableEq D] in
theorem extend_gram (M : Matrix D J ℂ) (v : E → ℂ) :
    extend M v * (extend M v)ᴴ = (weight v : ℂ) • (M * Mᴴ) := by
  ext i k
  rw [mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul,mul_apply,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [weight,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [extend,conjTranspose_apply,of_apply,Complex.ofReal_pow,
    ← Complex.conj_mul',Complex.star_def,map_mul]
  ring

theorem power_extend (b : ℝ) (M : Matrix D J ℂ) (v : E → ℂ) :
    schmidtPower (2*b) (extend M v) = (weight v)^b * schmidtPower (2*b) M :=
  power_aux b (weight_nn v) (extend_gram M v)

variable [DecidableEq J]

def purify (M : Matrix D J ℂ) (s : Finset ι → List (Split D J)) (v : Finset ι → E → ℂ) :=
  ∑ I, extend (evolve M (s I)) (v I)

theorem power_purify (hb : 0 < b) (hu : b ≤ 1/2)
    (M : Matrix D J ℂ) (s : Finset ι → List (Split D J)) (v : Finset ι → E → ℂ)
    (len : ∀ I, (s I).length = I.card) :
    schmidtPower (2*b) (purify M s v) ≤
      loss b (fun I => weight (v I)) * schmidtPower (2*b) M := by
  unfold purify
  refine (power_sum (by linarith only [hb] : 0 < 2*b) (by linarith only [hu]) _ _).trans ?_
  rw [loss,sum_mul]
  refine sum_le_sum ?_
  intro I _
  rw [power_extend,mul_comm _ ((weight (v I))^b),mul_assoc,← len]
  exact mul_le_mul_of_nonneg_left (evolve_cost hb hu M (s I))
    (Real.rpow_nonneg (weight_nn _) _)

end Monitoring.Clip
