import TwistOrbit

/-! Summing the signed pairing over the full record space. -/
noncomputable section
namespace Monitoring.Twist
open Finset Matrix
open scoped symmDiff
variable {k : ℕ} {J : Type*} [Fintype J]

def pair (q : Occ k) (X Y : Twin k J) : ℝ :=
  ∑ a, ∑ b, term q X Y a b

theorem sum_orbit (j : Fin k) (f : (Occ k × J) → (Occ k × J) → ℝ) :
    (∑ a, ∑ b, (f a b + f (flipCopy {j} a) (flipCopy {j} b))) =
    2 * (∑ a, ∑ b, f a b) := by
  simp only [sum_add_distrib]
  rw [two_mul]
  congr 1
  calc
    _ = ∑ a, ∑ b, f (flipCopy {j} a) b :=
      sum_congr rfl fun a _ => Equiv.sum_comp (flipCopy {j}) (f (flipCopy {j} a))
    _ = _ := Equiv.sum_comp (flipCopy {j}) (fun a => ∑ b, f a b)

theorem pair_site (s : ℝ) (q : Occ k) (j : Fin k) (X Y : Twin k J)
    (h : j ∈ q → empty {j} X ∧ empty {j} Y) :
    pair q (boostSite s j X) (boostSite (-s) j Y) = price s q j * pair q X Y := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  unfold pair
  rw [mul_left_comm (2:ℝ) (price s q j)]
  rw [← sum_orbit j (term q _ _), ← sum_orbit j (term q X Y)]
  simp only [mul_sum,price_pair s q j X Y h]

theorem pair_boost (s : ℝ) {q : Occ k} {X : Twin k J} (hx : empty q X)
    {l : List (Fin k)} (hd : l.Nodup) :
    pair q (boost s l X) (boost (-s) l X) =
      (∏ j ∈ l.toFinset, price s q j) * pair q X X := by
  induction l with
  | nil => simp [boost]
  | cons j r ih =>
    obtain ⟨hn,hr⟩ := List.nodup_cons.mp hd
    have h : j ∈ q → empty {j} (boost s r X) ∧ empty {j} (boost (-s) r X) := by
      intro hj
      have he : ∀ i ∈ r, i ∉ ({j} : Occ k) := by
        intro i hi hij
        rw [mem_singleton.mp hij] at hi
        exact hn hi
      exact ⟨rest_empty s (cut_empty hx hj) he, rest_empty (-s) (cut_empty hx hj) he⟩
    simp only [boost]
    rw [pair_site s q j _ _ h, ih hr,List.toFinset_cons,
        prod_insert (by simpa using hn), mul_assoc]

theorem pair_all (s : ℝ) {q : Occ k} {X : Twin k J} (hx : empty q X)
    {l : List (Fin k)} (hd : l.Nodup) (hq : q ⊆ l.toFinset) :
    pair q (boost s l X) (boost (-s) l X) =
      Real.cosh (4*s)^q.card * pair q X X := by
  rw [pair_boost s hx hd]
  have he : l.toFinset.filter (· ∈ q) = q := by
    ext j
    exact mem_filter.trans ⟨fun t => t.2,fun t => ⟨hq t,t⟩⟩
  simp only [price, ← prod_filter, he, prod_const]

end Monitoring.Twist
