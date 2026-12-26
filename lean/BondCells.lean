import BondTape

/-! The actual spacetime cells, including isolated occupied vertices.
Edges are read from the signed matrix history. No connectivity data
are supplied by a caller. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Relation
open scoped Classical
variable {I J Ω : Type*} {k n : ℕ} {ends : I → Occ k} {h : Tape k I n}

abbrev Cell (n k : ℕ) := Fin (n+1) × Fin k

def Step (ends : I → Occ k) (h : Tape k I n) (a b : Cell n k) : Prop :=
  (a.1 = b.1 ∧ ∃ i ∈ (read n h a.1.val).1.1, a.2 ∈ ends i ∧ b.2 ∈ ends i) ∨
  (a.2 = b.2 ∧ a.1.val+1 = b.1.val ∧ a.2 ∈ (read n h a.1.val).2.1) ∨
  (a.2 = b.2 ∧ b.1.val+1 = a.1.val ∧ a.2 ∈ (read n h a.1.val).2.2)

def cluster (ends : I → Occ k) (h : Tape k I n) (a : Cell n k) :=
  univ.filter (ReflTransGen (Step ends h) a)

def sites (S : Finset (Cell n k)) (j : ℕ) : Occ k :=
  univ.filter fun x => ∃ hj : j < n+1, (⟨j,hj⟩,x) ∈ S

theorem mem_sites {S : Finset (Cell n k)} {j : Fin (n+1)} {x : Fin k} :
    x ∈ sites S j.val ↔ (j,x) ∈ S := by
  simp [sites,j.isLt]

theorem mem_cluster {a b : Cell n k} :
    b ∈ cluster ends h a ↔ ReflTransGen (Step ends h) a b := by
  simp [cluster]

theorem root_mem (ends : I → Occ k) (h : Tape k I n) (a : Cell n k) :
    a ∈ cluster ends h a :=
  mem_cluster.mpr .refl

variable [DecidableEq I] [DecidableEq J] [Fintype J]
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}

theorem symmetric_step (ends : I → Occ k) (hh : h ∈ (tape J A U n).S) :
    Symmetric (Step ends h) := by
  intro a b hs
  rcases hs with ⟨ht,i,hi,hx,hy⟩ | ⟨he,ht,hx⟩ | ⟨he,ht,hx⟩
  · exact Or.inl ⟨ht.symm,i,ht ▸ hi,hy,hx⟩
  · refine Or.inr (Or.inr ⟨he.symm,ht,?_⟩)
    rw [← ht,read_match hh (by omega : a.1.val < n),← he]
    exact hx
  refine Or.inr (Or.inl ⟨he.symm,ht,?_⟩)
  rw [← ht,read_match hh (by omega : b.1.val < n)] at hx
  exact he ▸ hx

theorem cluster_eq (hh : h ∈ (tape J A U n).S) {a b c : Cell n k}
    (ha : c ∈ cluster ends h a) (hb : c ∈ cluster ends h b) :
    cluster ends h a = cluster ends h b := by
  have hs := ReflTransGen.symmetric (symmetric_step ends hh)
  have hab := (mem_cluster.mp ha).trans (hs (mem_cluster.mp hb))
  ext z
  rw [mem_cluster,mem_cluster]
  exact ⟨fun e => (hs hab).trans e,fun e => hab.trans e⟩

end Monitoring.Bond
