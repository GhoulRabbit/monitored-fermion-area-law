import Monitoring.GroupedRecords
import Monitoring.RecordMoment

/-! Attach a total-parity spectator bit before applying a parity-preserving record. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped Kronecker
variable {D J : Type*}

def totalBit (p : D → Bool) (q : J → Bool) (x : D × J) :=
  Bool.xor (p x.1) (q x.2)

def attachBit (p : D → Bool) (q : J → Bool) (M : Matrix D J ℂ) : Matrix D (J × Bool) ℂ :=
  Matrix.of fun i j => if totalBit p q (i,j.1) = j.2 then M i j.1 else 0

def keepBit (K : Operator (D × J)) : Operator (D × (J × Bool)) :=
  Matrix.of fun i j => if i.2.2 = j.2.2 then K (i.1,i.2.1) (j.1,j.2.1) else 0

def evenKernel (p : D → Bool) (q : J → Bool) (K : Operator (D × J)) :=
  ∀ x y, K x y ≠ 0 → totalBit p q x = totalBit p q y

variable [Fintype J]

theorem attachBit_gram (p : D → Bool) (q : J → Bool) (M : Matrix D J ℂ) :
    attachBit p q M * (attachBit p q M)ᴴ = flag p M * (flag p M)ᴴ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  cases hi : p i <;> cases hj : p j <;> cases ha : q a <;>
    simp [Fintype.sum_bool,attachBit,totalBit,flag,hi,hj,ha]

variable [Fintype D]

def evolve (K : Operator (D × J)) (M : Matrix D J ℂ) : Matrix D J ℂ :=
  Matrix.of fun i j => ∑ x, K (i,j) x * M x.1 x.2

theorem bit_split_sum {α : Type*} [Fintype α] (f : α → ℂ) (P : Prop) [Decidable P] :
      (if P then ∑ t, f t else 0) = ∑ t, if P then f t else 0 := by
    by_cases e : P <;> simp [e]
theorem bit_through {p : D → Bool} {q : J → Bool} {K : Operator (D × J)}
    (he : evenKernel p q K) (M : Matrix D J ℂ) :
    evolve (keepBit K) (attachBit p q M) = attachBit p q (evolve K M) := by
  ext i ⟨j,b⟩
  simp only [evolve,keepBit,attachBit,Matrix.of_apply,Fintype.sum_prod_type]
  rw [bit_split_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [bit_split_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : K (i,j) (a,c) = 0
  · simp [h]
  rw [he _ _ h]
  cases b <;> cases e : totalBit p q (a,c) <;> simp [Fintype.sum_bool,e]

variable {k : ℕ}

theorem twin_evolve (K : Operator (Occ k × J)) (M : Matrix (Occ k) J ℂ) :
    applyTwin (K ⊗ₖ K) (twinned M) = twinned (evolve K M) := by
  ext ⟨i,j⟩ ⟨l,a⟩
  simp only [applyTwin,Matrix.of_apply,Matrix.mulVec,dotProduct,pairVec,twinned,evolve,
    kronecker_apply]
  rw [Fintype.sum_prod_type]
  simp only [kronecker_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype J] in
theorem attached_even (q : J → Bool) (M : Matrix (Occ k) J ℂ) :
    evenState (fun t => Bool.xor t.2 (q t.1)) (attachBit labelParity q M) := by
  intro i j h
  cases he : labelParity i <;> cases hj : q j.1 <;> cases hb : j.2 <;>
    simp [attachBit,totalBit,he,hj,hb] at h ⊢

variable [DecidableEq J]

theorem bit_swap (q : J → Bool) (M : Matrix (Occ k) J ℂ) :
    schmidtSum (rotateSites univ (twinned (attachBit labelParity q M))) = swapCost M := by
  rw [physical_swap (attached_even _ _),rotation_schmidt,swapCost,physical_swap (flag_even _),
    rotation_schmidt,schmidt_gram (attachBit_gram _ _ _)]

theorem input_swap (q : J → Bool) {K : Operator (Occ k × J)}
    (he : evenKernel labelParity q K) (M : Matrix (Occ k) J ℂ) :
    schmidtSum (applyTwin (NormedSpace.exp ℂ (quarterAngle • regionG (J × Bool) univ))
      (applyTwin (keepBit K ⊗ₖ keepBit K) (twinned (attachBit labelParity q M)))) =
        swapCost (evolve K M) := by
  rw [flow_quarter,twin_evolve,bit_through he,bit_swap]

end Monitoring
