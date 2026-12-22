import Monitoring.LocalOutcome

/-! Chains of fixed interface labels. An interface records its full odd label and
the subset carried by one component. Successive layers may use different blocks. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff
variable {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem projected_label (s : Occ k) (X : Twin k J) : prescribed s (applyTwin (sector J s) X) := by
  intro a b h
  simp [applyTwin,sector,mulVec_diagonal,oddLabel,h]

abbrev CutLabel (k : ℕ) := Occ k × Occ k

inductive MarkPath {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J] :
    CutLabel k → CutLabel k → List (CutLabel k) → DoubleOp (Occ k × J) → Prop
  | nil (s D : Occ k) (h : D ⊆ s) : MarkPath (s,D) (s,D) [(s,D)] 1
  | cons {b : CutLabel k} {l : List (CutLabel k)} {R r s : Occ k}
      {F V : DoubleOp (Occ k × J)} (h : Commute (regionG J R) F)
      (g : MarkPath (s,R ∩ s) b l V) :
      MarkPath (r,R ∩ r) b ((r,R ∩ r) :: l) ((sector J r * F * sector J s) * V)

variable {a b : CutLabel k} {l : List (CutLabel k)} {U : DoubleOp (Occ k × J)}

theorem MarkPath.start (g : MarkPath a b l U) :
    a ∈ l ∧ a.2 ⊆ a.1 ∧
    ∀ X : Twin k J, prescribed b.1 X → prescribed a.1 (applyTwin U X) := by
  cases g with
  | nil _ _ hs =>
    refine ⟨List.mem_singleton_self _,hs,?_⟩
    intro X hX
    rwa [applyTwin_one]
  | cons _ _ =>
    refine ⟨List.mem_cons_self,inter_subset_right,?_⟩
    intro X _
    rw [applyTwin_mul,applyTwin_mul,applyTwin_mul]
    exact projected_label _ _

theorem MarkPath.transport (g : MarkPath a b l U) :
    travels (regionG J a.2) (regionG J b.2) U := by
  induction g with
  | nil => simp [travels]
  | cons h _ ih => exact travels_comp (component_step _ _ _ h) ih

theorem MarkPath.cut (g : MarkPath a b l U) {d : CutLabel k} (hd : d ∈ l) :
    d.2 ⊆ d.1 ∧ ∃ P Q : DoubleOp (Occ k × J), U = P * Q ∧
      travels (regionG J a.2) (regionG J d.2) P ∧
      travels (regionG J d.2) (regionG J b.2) Q ∧
      ∀ X, prescribed b.1 X → prescribed d.1 (applyTwin Q X) := by
  induction g with
  | nil s D hs =>
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨hs,1,1,by simp,by simp [travels],by simp [travels],?_⟩
    intro X hX
    rwa [applyTwin_one]
  | @cons b l R r s F V h g ih =>
    rcases List.mem_cons.mp hd with e|hm
    · subst d
      have G := MarkPath.cons (r:=r) h g
      exact ⟨G.start.2.1,1,_,(Matrix.one_mul _).symm,by simp [travels],
        G.transport,G.start.2.2⟩
    obtain ⟨hs,P,Q,eq,hP,hQ,hX⟩ := ih hm
    exact ⟨hs,(sector J r * F * sector J s) * P,Q,by simp only [eq,Matrix.mul_assoc],
      travels_comp (component_step s r R h) hP,hQ,hX⟩

end Monitoring
