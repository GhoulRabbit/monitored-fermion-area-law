import Monitoring.RegionFlow

/-! Projection to an interface and transport through a union of whole blocks. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff Kronecker
variable {k : ℕ} {J : Type*} [DecidableEq J]

abbrev PairSlot (k : ℕ) (J : Type*) := (Occ k × J) × (Occ k × J)

def oddLabel (a : PairSlot k J) : Occ k := a.1.1 ∆ a.2.1

def sector (J : Type*) [DecidableEq J] (s : Occ k) : DoubleOp (Occ k × J) :=
  diagonal fun a => if oddLabel a = s then 1 else 0

theorem siteG_entry (j : Fin k) (a b : PairSlot k J) :
    siteG J j a b =
    if b.1 = flipCopy {j} a.1 ∧ b.2 = flipCopy {j} a.2 ∧ j ∈ oddLabel a
    then 2 * jwSign j (oddLabel a) else 0 := by
  obtain ⟨a,c⟩ := a
  obtain ⟨b,d⟩ := b
  by_cases hb : b = flipCopy {j} a <;> by_cases hd : d = flipCopy {j} c <;>
    simp [siteG,doubledMajorana,majorana,kronecker_apply,hb,hd,amplitude_pair,oddLabel]

theorem siteG_label {j : Fin k} {a b : PairSlot k J} (h : siteG J j a b ≠ 0) :
    oddLabel a = oddLabel b ∧ j ∈ oddLabel a := by
  rw [siteG_entry] at h
  split at h
  next e =>
    refine ⟨?_,e.2.2⟩
    unfold oddLabel
    rw [e.1,e.2.1]
    exact (xor_both _ _ _).symm
  · contradiction

variable [Fintype J]

theorem sector_commute (s : Occ k) (j : Fin k) :
    Commute (sector J s) (siteG J j) := by
  rw [Commute,SemiconjBy]
  ext a b
  rw [sector,diagonal_mul,mul_diagonal]
  by_cases h : siteG J j a b = 0
  · simp [h]
  rw [(siteG_label h).1,mul_comm]

theorem sector_dead (s : Occ k) (j : Fin k) (hj : j ∉ s) :
    siteG J j * sector J s = 0 := by
  ext a b
  rw [sector,mul_diagonal,Matrix.zero_apply]
  split
  next h =>
    by_contra hn
    have e := siteG_label (left_ne_zero_of_mul hn)
    exact hj ((e.1.trans h) ▸ e.2)
  · simp

theorem sector_block_commute (s R : Occ k) :
    Commute (sector J s) (regionG J R) := by
  unfold regionG
  apply Commute.sum_right
  exact fun j _ => sector_commute s j

theorem sector_trim (s R : Occ k) :
    regionG J (R ∩ s) * sector J s = regionG J R * sector J s := by
  unfold regionG
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_subset inter_subset_left
  intro j hj h
  exact sector_dead s j (fun hm => h (mem_inter.mpr ⟨hj,hm⟩))

theorem trim_left (s R : Occ k) :
    sector J s * regionG J (R ∩ s) = sector J s * regionG J R := by
  rw [(sector_block_commute s _).eq,(sector_block_commute s R).eq,sector_trim]

theorem component_step (s r R : Occ k) {F : DoubleOp (Occ k × J)}
    (h : Commute (regionG J R) F) :
    travels (regionG J (R ∩ r)) (regionG J (R ∩ s)) (sector J r * F * sector J s) := by
  unfold travels
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,sector_trim,
    ← (sector_block_commute r R).eq,Matrix.mul_assoc (sector J r) _ F,h.eq,
    Matrix.mul_assoc (sector J r * F),trim_left,
    (sector_block_commute s R).eq]
  simp only [Matrix.mul_assoc]

theorem component_mark (s r R : Occ k) {K : Twin k J} (h : conserved (regionG J R) K)
    (z : ℂ) :
    travels (markedOp z (regionG J (R ∩ r))) (markedOp z (regionG J (R ∩ s)))
      (sector J r * (K ⊗ₖ K) * sector J s) :=
  travels_mark (component_step s r R (Commute.symm h)) z

end Monitoring
