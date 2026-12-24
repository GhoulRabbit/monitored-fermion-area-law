import Monitoring.FlipColumn

/-! One auxiliary column witnesses the joint norm of all row entries.
A left Majorana is an isometry, independently of the chosen input. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
open scoped Kronecker ComplexOrder
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] {k : ℕ}

def stack (a : B) (G : B → Matrix D D ℂ) : Matrix (D × B) (D × B) ℂ :=
  Matrix.of fun i j => if j.2 = a then G i.2 i.1 j.1 else 0

omit [DecidableEq D] in
theorem stack_gram (a : B) (G : B → Matrix D D ℂ) :
    (stack a G)ᴴ * stack a G =
      (∑ b, (G b)ᴴ * G b) ⊗ₖ pin a := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.sum_apply]
  by_cases hu : u = a
  · subst u
    by_cases hv : v = a
    · subst v
      rw [sum_comm]
      simp [stack,pin,mul_apply]
    · simp [stack,pin,hv,Ne.symm hv]
  · by_cases h : u = v
    · subst v
      simp [stack,pin,hu]
    · simp [stack,pin,hu,h]

def witness (a : Mode k) (ρ : Mat k) :=
  stack a (fun b => chainMajorana b * ρ)

theorem witness_gram (a : Mode k) (ρ : Mat k) :
    (witness a ρ)ᴴ * witness a ρ =
      ((2*k:ℕ) : ℂ) • ((ρᴴ * ρ) ⊗ₖ pin a) := by
  have e (b : Mode k) : (chainMajorana b * ρ)ᴴ * (chainMajorana b * ρ) = ρᴴ * ρ := by
    rw [conjTranspose_mul,chain_star,Matrix.mul_assoc,← Matrix.mul_assoc (chainMajorana b),
      cliff_square chain_relations,Matrix.one_mul]
  rw [witness,stack_gram]
  simp_rw [e]
  rw [sum_const,card_univ,mode_card]
  ext i j
  rw [Matrix.smul_apply,kronecker_apply,kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,nsmul_eq_mul,mul_assoc]

theorem witness_cost (a : Mode k) {ρ : Mat k} (hρ : ρ.PosSemidef) :
    schmidtSum (witness a ρ) = Real.sqrt (2*k) * ρ.trace.re := by
  let r := Real.sqrt (2*k)
  have e : (witness a ρ)ᴴ * witness a ρ =
      ((r:ℂ) • (ρ ⊗ₖ pin a))ᴴ * ((r:ℂ) • (ρ ⊗ₖ pin a)) := by
    rw [witness_gram,conjTranspose_smul,adj_tensor,pin_star,Matrix.smul_mul,Matrix.mul_smul,
      ← mul_kronecker_mul,pin_mul,smul_smul,Complex.star_def,Complex.conj_ofReal,
      ← Complex.ofReal_mul,← pow_two,show r^2 = 2*k from Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [schmidt_column_gram e,schmidt_smul_nn r (Real.sqrt_nonneg _),schmidt_tensor,
    pin_cost,mul_one,schmidt_positive hρ]

end Monitoring.Sector
