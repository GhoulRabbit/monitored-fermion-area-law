import Monitoring.FormParity

/-! A nonzero intertwiner, obtained by enforcing the generators one at a time. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ} {W : Mode k → Mat k}

def carries (W : Mode k → Mat k) (M : Mat k) (i : Mode k) : Prop :=
  M * chainMajorana i = W i * M

theorem carry_step (hw : majoranaRelations W) {M : Mat k} {i j : Mode k}
    (hij : j ≠ i) (hj : carries W M j) :
    carries W (W i * M * chainMajorana i) j ∧
      carries W (W i * M * occupationParity k) j := by
  have aux (T : Mat k) (ht : T * chainMajorana j = -(chainMajorana j * T)) :
      carries W (W i * M * T) j := by
    change W i * M * T * chainMajorana j = W j * (W i * M * T)
    rw [mul_assoc _ T,ht,mul_neg,← mul_assoc _ (chainMajorana j),mul_assoc (W i) M,
      show M * chainMajorana j = W j * M from hj,← mul_assoc (W i) (W j),
      cliff_cross hw hij,neg_mul,neg_mul,neg_neg]
    simp only [mul_assoc]
  exact ⟨aux _ (cliff_cross chain_relations hij),aux _ (parity_cross j)⟩

theorem carried_sum (hw : majoranaRelations W) (M : Mat k) (i : Mode k) :
    carries W (M + W i * M * chainMajorana i) i := by
  unfold carries
  rw [add_mul,mul_add,mul_assoc _ (chainMajorana i),cliff_square chain_relations,mul_one,
    ← mul_assoc (W i) _ (chainMajorana i),← mul_assoc (W i) (W i),cliff_square hw,one_mul,
    add_comm]

theorem carried_switch (hw : majoranaRelations W) {M : Mat k} {i : Mode k}
    (h : M + W i * M * chainMajorana i = 0) :
    carries W (W i * M * occupationParity k) i := by
  have e := eq_neg_of_add_eq_zero_left h
  unfold carries
  rw [mul_assoc _ (occupationParity k),parity_cross,mul_neg,← mul_assoc _ (chainMajorana i),
    ← mul_assoc (W i) _ (occupationParity k),← mul_assoc (W i) (W i),cliff_square hw,one_mul,
    ← neg_mul,← e]

theorem exists_carry_partial (hw : majoranaRelations W) (s : Finset (Mode k)) :
    ∃ M : Mat k, M ≠ 0 ∧ ∀ j ∈ s, carries W M j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M,hm,he⟩ := ih
    by_cases h : M + W i * M * chainMajorana i = 0
    · refine ⟨W i * M * occupationParity k,?_,?_⟩
      · intro hz
        apply hm
        calc
          M = W i * (W i * M * occupationParity k) * occupationParity k := by
            rw [mul_assoc,mul_assoc _ (occupationParity k),occupationParity_sq,mul_one,
              ← mul_assoc,cliff_square hw,one_mul]
          _ = 0 := by rw [hz,mul_zero,zero_mul]
      · intro j hj
        rcases mem_insert.mp hj with rfl|hjs
        · exact carried_switch hw h
        exact (carry_step hw (i := i) (j := j) (fun hji => hi (hji ▸ hjs)) (he j hjs)).2
    refine ⟨_,h,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hjs
    · exact carried_sum hw M _
    have he' := (carry_step hw (i := i) (j := j) (fun hji => hi (hji ▸ hjs)) (he j hjs)).1
    unfold carries
    rw [add_mul,mul_add,he j hjs,he']

theorem exists_carry (hw : majoranaRelations W) :
    ∃ M : Mat k, M ≠ 0 ∧ ∀ j, carries W M j := by
  simpa only [mem_univ,forall_true_left] using exists_carry_partial hw univ

end Monitoring.Frame
