import TwistWords
import RegionFlow
import SchmidtHom

noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem coeff_cost {z : ℂ} (hz : ‖z‖ ≤ 1) (M : Twin k J) :
    schmidtSum (z • M) ≤ schmidtSum M := by
  by_cases h : z = 0
  · rw [h, zero_smul, schmidt_zero_matrix]
    exact schmidt_nonneg _
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  have hp : star (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) = 1 := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal,
      div_mul_div_comm, Complex.conj_mul', pow_two, div_self (mul_ne_zero hn hn)]
  rw [← show (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z by field_simp, MulAction.mul_smul,
    schmidt_smul_nn _ (norm_nonneg _), schmidt_phase hp]
  exact mul_le_of_le_one_left (schmidt_nonneg _) hz

def inputMap (F : DoubleOp (Occ k × J)) (K : Mat k) (X : Matrix (Occ k) J ℂ) :
    Mat k →ₗ[ℂ] Twin k J where
  toFun A := applyTwin F (join (K * X) (K * (A * X)))
  map_add' A B := by
    ext a b
    simp [applyTwin, pairVec, join, Matrix.add_mul, Matrix.mul_add, mulVec, dotProduct,
      mul_add, Finset.sum_add_distrib]
  map_smul' z A := by
    ext a b
    simp [applyTwin, pairVec, join, Matrix.smul_mul, Matrix.mul_smul, mulVec, dotProduct,
      Finset.mul_sum, mul_left_comm]

theorem fixed_cost (T : Mat k →ₗ[ℂ] Twin k J) (P : Oriented k)
    (r : List (Fin k)) (hr : r.Nodup) :
    schmidtSum (T (eraseModes P r)) ≤
      ∑ I : Index k with r.length = I.card, schmidtSum (T (word I)) := by
  let A := eraseModes P r
  have he : (∑ I : Index k with r.length = I.card, coeff A I • word I) = A := by
    refine Eq.trans ?_ (word_expansion A)
    apply Finset.sum_subset (filter_subset _ _)
    intro I hi hn
    rw [(erase_degree P r hr I).2 (fun e => hn (mem_filter.mpr ⟨hi,e⟩)), zero_smul]
  change schmidtSum (T A) ≤ _
  conv_lhs => rw [← he, map_sum]
  refine (schmidt_sum _ _).trans (sum_le_sum fun I _ => ?_)
  rw [map_smul]
  exact coeff_cost (erase_degree P r hr I).1 _

end Monitoring.Twist
