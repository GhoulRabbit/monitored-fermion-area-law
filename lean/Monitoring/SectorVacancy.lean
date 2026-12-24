import Monitoring.SectorWord
import Monitoring.ClipRatio

/-! The words consisting of first generators move the chosen occupation to
the vacuum with a coefficient of modulus one. -/
noncomputable section
namespace Monitoring.Sector
open Matrix Finset Frame Clip
variable {k : ℕ} {E : Type*} [Fintype E]

def label (I : Occ k) : Index k :=
  I.map ⟨fun j => (j,false),fun _ _ h => (Prod.mk.inj h).1⟩

theorem label_card (I : Occ k) : (label I).card = I.card := card_map _

theorem label_false (I : Occ k) : ∀ u ∈ label I, u.2 = false := by
  intro u h
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  rfl

theorem label_sites (I : Occ k) : (label I).image Prod.fst = I := by
  ext i
  simp [label,mem_image,mem_map]

theorem label_injective (k : ℕ) : Function.Injective (label (k := k)) := by
  intro I J h
  rw [← label_sites I,← label_sites J,h]

theorem zero_entry (I : Occ k) (J : Occ k) (h : J ≠ I) :
    word (label I) ∅ J = 0 :=
  word_supports (label I) (label_false I) J (by rwa [label_sites])

theorem unit_entry (I : Occ k) : ‖word (label I) ∅ I‖^2 = 1 := by
  have e := congrArg (fun M : Mat k => M ∅ ∅) (word_unit (label I))
  simp only [mul_apply,conjTranspose_apply,one_apply_eq] at e
  rw [sum_eq_single I] at e
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_one,← Complex.conj_mul',mul_comm]
    exact e
  · intro J _ hj
    rw [zero_entry I J hj,zero_mul]
  · simp

omit [Fintype E] in
theorem vacuum_entry (I : Occ k) (Y : Matrix (Occ k) E ℂ) (j : E) :
    (word (label I) * Y) ∅ j = word (label I) ∅ I * Y I j := by
  rw [mul_apply,sum_eq_single I]
  · intro J _ hj
    rw [zero_entry I J hj,zero_mul]
  · simp

theorem vacuum_weight (I : Occ k) (Y : Matrix (Occ k) E ℂ) :
    Clip.weight (fun j => (word (label I) * Y) ∅ j) = Clip.weight (fun j => Y I j) := by
  simp only [Clip.weight,vacuum_entry,norm_mul,mul_pow,unit_entry,one_mul]

end Monitoring.Sector
