import Monitoring.SectorBorn
import Monitoring.OneLeg

/-! We keep the record weight in every summand, even at a singular normal form. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped symmDiff
variable {k : ℕ} {E : Type*} [Fintype E] {s : ℝ} {t : Data k}

def occupation (s : ℝ) (t : Data k) (X : Matrix (Occ k) E ℂ) : Modes (Fin k) where
  r := ratios t
  f := fun J => s^2 * probabilities t.2.1 X J
  r0 := fun i => (t.2.2 i).property.1
  r1 := fun i => (t.2.2 i).property.2
  f0 := fun _ => mul_nonneg (sq_nonneg _) (Clip.weight_nn _)

theorem occupation_density {K : Mat k} (eq : K = (s:ℂ) • normal chainMajorana t)
    (X : Matrix (Occ k) E ℂ) : (occupation s t X).density = probabilityWeight (K * X) := by
  rw [← probabilities_sum t.1, Modes.density]
  refine sum_congr rfl fun J _ => ?_
  simp only [Modes.mass,occupation,ratios,probabilities,rows_normal eq,weight_factor,
    mul_pow,singularProduct,← Finset.prod_pow]
  ring

theorem spin_diagonal (r : Box k) (u : Mode k) :
    chainMajorana u * occDiag r =
      diagonal (fun J : Occ k => (singularProduct r (J ∆ {u.1}) : ℂ)) * chainMajorana u := by
  ext I J
  rw [occDiag,mul_diagonal,diagonal_mul,majorana_entry]
  split
  · subst J
    rw [singularProduct,Complex.ofReal_prod,mul_comm]
  · simp

theorem cross_product (r : Box k) (i : Fin k) (J : Occ k) :
    singularProduct r J * singularProduct r (J ∆ {i}) =
      (r i).val * ∏ j ∈ J.erase i, (r j).val^2 := by
  rw [singularProduct,singularProduct,Finset.prod_pow,pow_two]
  by_cases h : i ∈ J
  · have e : J ∆ {i} = J.erase i := by
      ext j
      by_cases he : j = i <;> simp [mem_symmDiff,h,he]
    rw [e,← mul_prod_erase J _ h,mul_assoc]
  · have e : J ∆ {i} = insert i J := by
      ext j
      by_cases he : j = i <;> simp [mem_symmDiff,h,he]
    rw [e,erase_eq_of_not_mem h,prod_insert h,mul_left_comm]

def flipFactor (r : Box k) (i : Fin k) (J : Occ k) :=
  (r i).val * ∏ j ∈ J.erase i, (r j).val^2

theorem double_flip (r : Box k) (u : Mode k) :
    occDiag r * chainMajorana u * occDiag r * chainMajorana u =
      diagonal (fun J => (flipFactor r u.1 J : ℂ)) := by
  rw [Matrix.mul_assoc (occDiag r),spin_diagonal,Matrix.mul_assoc,Matrix.mul_assoc,
    cliff_square chain_relations,Matrix.mul_one,occDiag,diagonal_mul_diagonal]
  apply congrArg (fun w : Occ k → ℂ => diagonal w)
  funext I
  change (∏ j ∈ I, ((r j).val : ℂ)) * (singularProduct r (I ∆ {u.1}) : ℂ) =
    (flipFactor r u.1 I : ℂ)
  rw [← Complex.ofReal_prod,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (cross_product r u.1 I)

end Monitoring.Sector
