import Transport

/-! Counting visits at the narrowest interface.  Blocks may have different
sizes in different layers.  Overlap is allowed in this upper estimate. -/
noncomputable section
namespace Monitoring.Twist
open Finset Real

structure Visits (k M : ℕ) (B : Type*) where
  odd : Fin (M + 1) → Finset (Fin k)
  seen : Fin M → Finset B
  sites : Fin M → B → Finset (Fin k)
  edges : Fin M → B → ℕ
  covered : ∀ i, odd i.castSucc ⊆ (seen i).biUnion (sites i)
  size : ∀ i, ∀ b ∈ seen i, (sites i b).card ≤ edges i b + 1

namespace Visits
variable {k M : ℕ} {B : Type*} (V : Visits k M B)

def narrow : Fin (M+1) :=
  Classical.choose (exists_min_image univ (fun i => (V.odd i).card) univ_nonempty)

def width := (V.odd V.narrow).card

theorem minimal (i : Fin (M+1)) : V.width ≤ (V.odd i).card :=
  (Classical.choose_spec (exists_min_image univ (fun j => (V.odd j).card)
    univ_nonempty)).2 i (mem_univ _)

def horizontal := ∑ i, ∑ b ∈ V.seen i, V.edges i b
def vertical := ∑ i, (V.seen i).card

theorem span : M * V.width ≤ V.horizontal + V.vertical := by
  unfold horizontal vertical
  rw [← sum_add_distrib]
  calc
    M * V.width = ∑ _i : Fin M, V.width := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      calc
        V.width ≤ (V.odd i.castSucc).card := V.minimal _
        _ ≤ ((V.seen i).biUnion (V.sites i)).card := card_le_card (V.covered i)
        _ ≤ ∑ b ∈ V.seen i, (V.sites i b).card := card_biUnion_le
        _ ≤ ∑ b ∈ V.seen i, (V.edges i b + 1) := sum_le_sum (V.size i)
        _ = _ := by simp [sum_add_distrib]

def charge (θ a b P : ℝ) :=
  if V.width = 0 then 0 else
    2 * exp (2 * |θ| * V.width) * (P * (exp (-a)^V.horizontal * exp (-b)^V.vertical))

theorem charge_nonneg {P : ℝ} (hp : 0 ≤ P) (θ a b : ℝ) : 0 ≤ V.charge θ a b P := by
  unfold charge
  split
  · exact le_rfl
  · positivity

theorem charge_bound {u a b θ P : ℝ} (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (ht : |θ| = M*u/4) (hp : 0 ≤ P) :
    V.charge θ a b P ≤ 2 * exp (-(M:ℝ)*u/2) * P := by
  unfold charge
  split
  · positivity
  · rename_i h
    rw [ht, show 2 * ((M:ℝ) * u/4) = M*u/2 by ring]
    exact thin_cost hu ha hb (Nat.one_le_iff_ne_zero.mpr h) V.span hp

end Visits
end Monitoring.Twist
