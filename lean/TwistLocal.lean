import TwistFilter

/-! Moving a marked generator through a block with partial boundary
labels. Sites outside the block are left completely unmeasured. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset MeasureTheory
variable {k : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem mask_commute (D s R : Occ k) : Commute (mask J D s) (regionG J R) := by
  rw [← mask_sum]
  apply Commute.sum_left
  intro a _
  exact sector_block_commute a R

theorem mask_trim (D s R : Occ k) (hR : R ⊆ D) :
    regionG J (R ∩ s) * mask J D s = regionG J R * mask J D s := by
  rw [← mask_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  have e : R ∩ s = R ∩ a := by
    ext i
    by_cases h : i ∈ R
    · simp only [mem_inter,h,true_and]
      exact ((mem_filter.mp ha).2 i (hR h)).symm
    · simp [h]
  rw [e,sector_trim]

theorem mask_left (D s R : Occ k) (hR : R ⊆ D) :
    mask J D s * regionG J (R ∩ s) = mask J D s * regionG J R := by
  rw [(mask_commute D s _).eq,(mask_commute D s R).eq,mask_trim D s R hR]

def through (D r s : Occ k) (A : DoubleOp (Occ k × J)) :=
  mask J D r * A * mask J D s

theorem through_transport (D r s R : Occ k) (hR : R ⊆ D) {A : DoubleOp (Occ k × J)}
    (h : Commute (regionG J R) A) :
    travels (regionG J (R ∩ r)) (regionG J (R ∩ s)) (through D r s A) := by
  unfold travels through
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mask_trim _ _ _ hR,
    ← (mask_commute D r R).eq,Matrix.mul_assoc (mask J D r) _ A,h.eq,
    Matrix.mul_assoc (mask J D r * A),mask_left _ _ _ hR,(mask_commute D s R).eq]
  simp only [Matrix.mul_assoc]

theorem through_odd (D r s : Occ k) (A : DoubleOp (Occ k × J)) (X : Twin k J) :
    oddOn (D ∩ r) (applyTwin (through D r s A) X) := by
  rw [through,Matrix.mul_assoc,applyTwin_mul]
  exact mask_odd _ _ _

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}
    {A : Ω → DoubleOp (Occ k × J)} {a : ℝ}

theorem through_entries (D r s : Occ k) (hA : entrywise A) :
    entrywise (fun ω => through D r s (A ω)) :=
  ((constant_entries _).product hA).product (constant_entries _)

theorem through_price (D r s : Occ k) (ha : 0 ≤ a)
    (h : ∀ Y : Twin k J, oddOn (D ∩ s) Y →
      recordPrice ξ (fun ω => applyTwin (A ω) Y) (a * schmidtSum Y)) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (through D r s (A ω)) X) (a * schmidtSum X) := by
  have p := h _ (mask_odd D s X)
  have hp := p.dominate (show (0:ℝ) ≤ 1 by norm_num)
    ((constant_entries (mask J D r)).twin p.1) (fun ω => by
      rw [one_mul]
      exact mask_price _ _ _)
  rw [one_mul] at hp
  simp only [through,applyTwin_mul]
  exact ⟨hp.1,hp.2.1,hp.2.2.trans (mul_le_mul_of_nonneg_left (mask_price D s X) ha)⟩

end Monitoring.Twist
