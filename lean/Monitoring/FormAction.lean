import Monitoring.FormIsometry

/-! The induced linear action on Majorana coefficients. Columns record generator images. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

abbrev Coeff (k : ℕ) := Matrix (Mode k) (Mode k) ℂ

def transports (A : Mat k) (R : Coeff k) : Prop :=
  ∀ i, A * chainMajorana i = lin (fun j => R j i) * A

theorem chosen_action {A : Mat k} (h : moves A) : ∃ R : Coeff k, transports A R := by
  have aux (i : Mode k) : ∃ u, A * chainMajorana i = lin u * A := by
    obtain ⟨X,hx,e⟩ := h _ (mode_mem i)
    obtain ⟨u,rfl⟩ := coords hx
    exact ⟨u,e⟩
  choose u hu using aux
  exact ⟨Matrix.of fun j i => u i j, hu⟩

theorem lin_mulVec (R : Coeff k) (x : Mode k → ℂ) :
    lin (R *ᵥ x) = ∑ i, x i • lin (fun j => R j i) := by
  simp only [lin,Matrix.mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem transports.apply {A : Mat k} {R : Coeff k} (h : transports A R)
    (x : Mode k → ℂ) : A * lin x = lin (R *ᵥ x) * A := by
  rw [lin_mulVec]
  conv_lhs => rw [lin,Finset.mul_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,h,smul_mul_assoc]

theorem transports.mul {A B : Mat k} {R S : Coeff k}
    (hA : transports A R) (hB : transports B S) : transports (A * B) (R * S) := by
  intro i
  rw [mul_assoc,hB,← mul_assoc,hA.apply,mul_assoc]
  rfl

theorem transports.car {A : Mat k} {R : Coeff k} (h : transports A R)
    (ha : IsUnit A) : Rᵀ * R = 1 := by
  ext i j
  let X := fun i => lin (fun a => R a i)
  have aux (p q : Mode k) : X p * X q * A = A * (chainMajorana p * chainMajorana q) := by
    unfold X
    rw [mul_assoc,← h,← mul_assoc,← h,mul_assoc]
  rw [Matrix.mul_apply,Matrix.one_apply]
  apply smul_two_inj (k := k)
  apply ha.mul_left_inj.mp
  change ((∑ a, R a i * R a j) • (1 + 1 : Mat k)) * A = _
  rw [← car_lin,add_mul,aux i j,aux j i,← mul_add,chain_relations]
  by_cases h' : i = j
  · subst j
    simp [mul_add,add_mul]
  simp [h',Ne.symm h']

theorem transports.reverse {A : Mat k} {R : Coeff k} (h : transports A R)
    (x : Mode k → ℂ) : lin x * Aᴴ = Aᴴ * lin ((Rᴴ)ᵀ *ᵥ x) := by
  rw [lin_mulVec]
  conv_lhs => rw [lin,Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg Matrix.conjTranspose (h i)
  simp only [conjTranspose_mul,chain_star,lin_star] at he
  rw [smul_mul_assoc,mul_smul_comm,he]
  rfl

theorem transports.adjoint {A : Mat k} {R : Coeff k} (h : transports A R)
    (ha : IsUnit A) : transports Aᴴ Rᴴ := by
  have e : (Rᴴ)ᵀ * Rᴴ = 1 := by
    have f := congrArg Matrix.conjTranspose (Matrix.mul_eq_one_comm.mp (h.car ha))
    rw [conjTranspose_mul,conjTranspose_one] at f
    exact f
  intro i
  rw [h.reverse]
  have z : (Rᴴ)ᵀ *ᵥ (fun j => Rᴴ j i) = fun j => (1 : Coeff k) j i := by
    funext j
    exact congrArg (fun M : Coeff k => M j i) e
  rw [z]
  simp [lin,Matrix.one_apply,ite_smul]

end Monitoring.Frame
