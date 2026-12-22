import Monitoring.MajoranaEntries
import Monitoring.QuadraticTransfer
import Monitoring.TwinAction

/-! Identification of the block generator on individual occupation labels. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff Kronecker
variable {k : ℕ} {J : Type*} [DecidableEq J]

def doubledMajorana (J : Type*) [DecidableEq J] (u : Mode k) :=
    majorana J u ⊗ₖ majorana J u

def siteG (J : Type*) [DecidableEq J] (j : Fin k) :=
    doubledMajorana J (j,false) + doubledMajorana J (j,true)

def regionG (J : Type*) [DecidableEq J] (R : Occ k) :=
  ∑ j ∈ R, siteG J j

theorem region_eq_block (R : Occ k) :
    regionG J R = blockG (R ×ˢ (Finset.univ : Finset Bool)) (majorana J) := by
  unfold blockG
  rw [Finset.sum_product]
  simp only [Fintype.sum_bool,regionG,siteG,doubledMajorana]
  apply Finset.sum_congr rfl
  intros
  exact add_comm _ _

theorem amplitude_pair (j : Fin k) (a c : Occ k) :
    amplitude (j,false) a * amplitude (j,false) c +
    amplitude (j,true) a * amplitude (j,true) c =
      if j ∈ a ∆ c then 2 * jwSign j (a ∆ c) else 0 := by
  rw [jw_xor]
  by_cases h : j ∈ a <;> by_cases g : j ∈ c <;>
    simp [mem_symmDiff,h,g,amplitude,siteSign] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

variable [Fintype J]

theorem doubled_action (u : Mode k) (X : Twin k J) (a b : Occ k × J) :
    applyTwin (doubledMajorana J u) X a b =
      amplitude u a.1 * amplitude u b.1 * X (flipCopy {u.1} a) (flipCopy {u.1} b) := by
  rw [doubledMajorana,applyTwin_kron,Matrix.mul_apply]
  simp only [transpose_apply,majorana_mul]
  simp [majorana,mul_ite]
  ring

theorem siteG_action (j : Fin k) (X : Twin k J) (a b : Occ k × J) :
    applyTwin (siteG J j) X a b =
    if j ∈ a.1 ∆ b.1 then 2 * pairFlip j X a b else 0 := by
  rw [siteG,applyTwin_add,Matrix.add_apply,doubled_action,doubled_action]
  dsimp only
  rw [← add_mul,amplitude_pair]
  split <;> simp [pairFlip,mul_assoc]

theorem regional_conservation {T : Type*} (R : Occ k)
    (s : Finset T) (u : T → ℂ) (i j : T → Mode k)
    (h : ∀ t ∈ s, (i t).1 ∈ R ↔ (j t).1 ∈ R) :
    conserved (regionG J R)
      (NormedSpace.exp ℂ (∑ t ∈ s, u t • (majorana J (i t) * majorana J (j t)))) := by
  rw [region_eq_block]
  apply quadratic_conservation concrete_relations
  intro t ht
  simpa only [Finset.mem_product,Finset.mem_univ,and_true] using h t ht

end Monitoring
