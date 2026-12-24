import Monitoring.SelectionNormalizer
import Monitoring.QuadraticTransfer
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
open scoped Kronecker

variable {k : ℕ}

theorem chain_star (u : Mode k) : (chainMajorana u)ᴴ = chainMajorana u := by
  ext a b
  exact congrArg (fun M => M (a,()) (b,())) (majorana_hermitian (J := Unit) u)

theorem chain_relations : majoranaRelations (chainMajorana (k := k)) := by
  intro u v
  ext a b
  have h := congrArg (fun M => M (a,()) (b,())) (concrete_relations (J := Unit) u v)
  split_ifs at h ⊢ <;> simpa [chainMajorana,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.one_apply] using h

abbrev Mat (k : ℕ) := Operator (Occ k)

theorem conserved_slice {A : Mat k}
    (h : conserved (blockG univ chainMajorana) A)
    (p q : Occ k) :
    (∑ u, (A * chainMajorana u) p q • (A * chainMajorana u)) =
      ∑ u, (chainMajorana u * A) p q • (chainMajorana u * A) := by
  ext a b
  have hh : (A ⊗ₖ A) * blockG univ chainMajorana =
     blockG univ chainMajorana * (A ⊗ₖ A) := h
  rw [blockG,Finset.mul_sum,Finset.sum_mul] at hh
  simp only [← mul_kronecker_mul] at hh
  have e := congrArg (fun M => M (a,p) (b,q)) hh
  simpa only [Matrix.sum_apply,kroneckerMap_apply,kronecker,
    Matrix.smul_apply,smul_eq_mul,mul_comm] using e

def targets (A : Mat k) : Submodule ℂ (Mat k) where
  carrier := {X | ∃ Y ∈ modes k, X = Y * A}
  zero_mem' := ⟨0,(modes k).zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨Y,hY,rfl⟩ ⟨Z,hZ,rfl⟩
    exact ⟨Y+Z,(modes k).add_mem hY hZ,by rw [add_mul]⟩
  smul_mem' := by
    rintro c _ ⟨Y,hY,rfl⟩
    exact ⟨c • Y,(modes k).smul_mem c hY,by rw [smul_mul_assoc]⟩

def slice (X : Mode k → Mat k) (p q : Occ k) :=
  ∑ u, X u p q • X u

theorem slice_mem {A : Mat k} (h : conserved (blockG univ chainMajorana) A) (p q : Occ k) :
    slice (fun u => A * chainMajorana u) p q ∈ targets A := by
  rw [slice,conserved_slice h]
  refine Submodule.sum_mem _ (fun u _ => (targets A).smul_mem _ ?_)
  exact ⟨chainMajorana u,mode_mem u,rfl⟩

theorem slice_left {X : Mode k → Mat k} {N : Submodule ℂ (Mat k)}
    (h : ∀ p q, slice X p q ∈ N) (B : Mat k) (p q : Occ k) :
    (∑ u, (B * X u) p q • X u) ∈ N := by
  simp only [Matrix.mul_apply,Finset.sum_smul,MulAction.mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  exact Submodule.sum_mem _ (fun i _ => N.smul_mem _ (h i q))

theorem slice_both {X : Mode k → Mat k} {N : Submodule ℂ (Mat k)}
    (h : ∀ p q, slice X p q ∈ N) (B C : Mat k) (p q : Occ k) :
    (∑ u, (B * X u * C) p q • X u) ∈ N := by
  have ee (u : Mode k) : (B * X u * C) p q =
      ∑ i, C i q * (B * X u) p i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    exact fun i _ => mul_comm _ _
  simp only [ee,Finset.sum_smul,MulAction.mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  exact Submodule.sum_mem _ (fun i _ => N.smul_mem _ (slice_left h B p i))

theorem conserved_moves {A : Mat k} (ha : IsUnit A)
    (h : conserved (blockG univ chainMajorana) A) : moves A := by
  apply moves_of_generators
  intro i
  let Z : Mat k := ↑ha.unit⁻¹
  have hz : Z * A = 1 := ha.val_inv_mul
  let e : Occ k := ∅
  have h1 := slice_left (slice_mem h) (chainMajorana i * Z) e e
  have h2 := slice_both (slice_mem h) Z (chainMajorana i) e e
  have ht := (targets A).add_mem h1 h2
  simp only [← Finset.sum_add_distrib,← add_smul,← Matrix.add_apply] at ht
  have hc (j : Mode k) :
      ((chainMajorana i * Z * (A * chainMajorana j)) +
        (Z * (A * chainMajorana j) * chainMajorana i)) e e =
         if j = i then (2 : ℂ) else 0 := by
    rw [Matrix.mul_assoc (chainMajorana i),← Matrix.mul_assoc Z,hz,Matrix.one_mul,
      chain_relations i j]
    split_ifs <;> simp
    norm_num
  change (∑ j, ((chainMajorana i * Z * (A * chainMajorana j)) +
    (Z * (A * chainMajorana j) * chainMajorana i)) e e • (A * chainMajorana j)) ∈ targets A at ht
  simp only [hc,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at ht
  have hu := (targets A).smul_mem (2 : ℂ)⁻¹ ht
  rw [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hu
  exact hu

theorem star_pair (A : Mat k) : (A ⊗ₖ A)ᴴ = Aᴴ ⊗ₖ Aᴴ := by
  ext a b
  simp [conjTranspose_apply,kroneckerMap_apply,kronecker,mul_comm]

theorem conserved_adjoint {A : Mat k}
    (h : conserved (blockG univ chainMajorana) A) :
    conserved (blockG univ chainMajorana) Aᴴ := by
  have hs : (blockG univ (chainMajorana (k := k)))ᴴ =
      blockG univ chainMajorana := by
    simp only [blockG,conjTranspose_sum,star_pair,chain_star]
  have e := congrArg Matrix.conjTranspose h.eq
  rw [conjTranspose_mul,conjTranspose_mul,hs,star_pair] at e
  exact e.symm

theorem regular_conserved {A : Mat k} (ha : IsUnit A)
    (h : conserved (blockG univ chainMajorana) A) : regular A := by
  have hi : IsUnit Aᴴ := by
    have e := ha.star
    exact e
  exact ⟨ha,conserved_moves ha h,conserved_moves hi (conserved_adjoint h)⟩

theorem regular_quadratic {T : Type*} (s : Finset T) (a : T → ℂ) (i j : T → Mode k) :
    regular (NormedSpace.exp ℂ
      (∑ t ∈ s, a t • (chainMajorana (i t) * chainMajorana (j t)))) :=
  regular_conserved (Matrix.isUnit_exp ℂ _)
    (quadratic_conservation chain_relations s a i j (by simp))

end Monitoring.Frame
