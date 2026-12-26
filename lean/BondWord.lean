import BondTravel
import LocalOutcome

/-! A gate acts on the active graph if each of its Majorana pairs
belongs to a single site or to a bond with nonzero switch. This
permits arbitrary finite sums and all diagonal single-site records. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector
open scoped Kronecker
variable {I J Ω : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    {ends : I → Occ k} {u : I → ℂ} {R : Occ k} {A : Mat k}

def gateSet (ends : I → Occ k) (u : I → ℂ) : Set (Mat k) :=
  {B | ∃ (s : ℕ) (a : Fin s → ℂ) (i j : Fin s → Mode k),
    (∀ t, (i t).1 = (j t).1 ∨ ∃ e, u e ≠ 0 ∧ (i t).1 ∈ ends e ∧ (j t).1 ∈ ends e) ∧
    B = NormedSpace.exp ℂ (∑ t, a t • (chainMajorana (i t) * chainMajorana (j t)))}

def realizes (ends : I → Occ k) (U : (I → ℂ) → Ω → Mat k) : Prop :=
  ∀ u ω, ∃ w : List (Frame.Step k),
    (∀ s ∈ w, s.allowed (gateSet ends u)) ∧ U u ω = runWord w 0

theorem gate_subset : gateSet ends u ⊆ quadraticGates k := by
  rintro _ ⟨s,a,i,j,_,he⟩
  exact ⟨s,a,i,j,he⟩

theorem gate_conserved (hA : A ∈ gateSet ends u)
    (he : ∀ e, u e ≠ 0 → ∀ x ∈ R, x ∈ ends e → ends e ⊆ R) :
    conserved (blockG (R ×ˢ univ) chainMajorana) A := by
  obtain ⟨s,a,i,j,h,rfl⟩ := hA
  apply quadratic_conservation chain_relations
  intro t _
  simp only [mem_product,mem_univ,and_true]
  rcases h t with h|⟨e,hx,hi,hj⟩
  · rw [h]
  exact ⟨fun g => he e hx _ g hi hj,fun g => he e hx _ g hj hi⟩

theorem lifted_region (J : Type*) [DecidableEq J] [Fintype J]
    (h : conserved (blockG (R ×ˢ univ) chainMajorana) A) :
    conserved (regionG J R) (onFirst J A) := by
  have h' := h.eq
  rw [blockG,Matrix.mul_sum,Matrix.sum_mul] at h'
  simp only [← mul_kronecker_mul] at h'
  rw [conserved,Commute,SemiconjBy,region_eq_block,blockG,Matrix.mul_sum,Matrix.sum_mul]
  simp only [majorana_lift,onFirst,← mul_kronecker_mul,Matrix.mul_one]
  ext ⟨⟨a,i⟩,⟨b,j⟩⟩ ⟨⟨c,p⟩,⟨d,v⟩⟩
  have hh := congrArg (fun M => M (a,b) (c,d)) h'
  simp only [Matrix.sum_apply,kronecker_apply] at hh ⊢
  by_cases hi : i = p <;> by_cases hj : j = v <;> simp [one_apply,hi,hj]
  simpa using hh

omit [Fintype J] in
theorem lifted_outcome (i : Fin k) (a b : ℂ) :
    onFirst J (twoValues i a b) = outcome J i a b := by
  ext ⟨x,j⟩ ⟨y,l⟩
  by_cases h : x = y
  · subst y
    by_cases e : j = l
    · subst l
      simp [onFirst,twoValues,outcome,response,kronecker_apply]
    simp [onFirst,twoValues,outcome,response,kronecker_apply,one_apply,e,diagonal_apply]
  simp [onFirst,twoValues,outcome,response,kronecker_apply,h,diagonal_apply]

theorem gate_word {w : List (Frame.Step k)} (hw : ∀ s ∈ w, s.allowed (gateSet ends u))
    (he : ∀ e, u e ≠ 0 → ∀ x ∈ R, x ∈ ends e → ends e ⊆ R) :
    conserved (regionG J R) (onFirst J (runWord w 0)) := by
  induction w with
  | nil =>
    simp only [runWord,List.map_nil,List.prod_nil,onFirst,one_kronecker_one]
    exact conserved_id _
  | cons s w ih =>
    have hs : conserved (regionG J R) (onFirst J (s.run 0)) := by
      have ha := hw s List.mem_cons_self
      cases s with
      | fixed B => exact lifted_region J (gate_conserved ha he)
      | readout i a b =>
        rw [Frame.Step.run,lifted_outcome]
        exact outcome_conservation _ _ _ _
    have hp := conserved_mul hs (ih (fun t ht => hw _ (List.mem_cons_of_mem _ ht)))
    simpa only [runWord,List.map_cons,List.prod_cons,onFirst,← mul_kronecker_mul,
      Matrix.mul_one] using hp

theorem realizes.rule {U : (I → ℂ) → Ω → Mat k} (h : realizes ends U) :
    regionRule J ends U := by
  intro R u he ω
  obtain ⟨w,hw,eq⟩ := h u ω
  unfold bondPair pairOp
  rw [eq]
  exact (gate_word (J:=J) hw he).symm

end Monitoring.Bond
