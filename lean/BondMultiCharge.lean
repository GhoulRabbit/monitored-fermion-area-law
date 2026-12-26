import BondMultiSparse

/-! Multiplicativity is exact before estimating the analytic family.
The Cauchy radii can be charged simultaneously for all active bonds,
and each isolated site is counted exactly once. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Relation MeasureTheory Frontier
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g q : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I} {D : Occ k}

def expense (x h ν a : ℝ) := (2*reduced x*h+2*((reduced x)^2+1/4)*ν)*(1/(2*a))

def multiCharge (F s : Finset I) (S : Occ k) (x h ν a : ℝ) :=
  (∏ e ∈ F, oddRate (decide (e ∈ s)) (reduced x) * Real.exp (expense x h ν a)) *
    ∏ _i ∈ S, Real.exp (-a*(1/(2*a)))

omit [Fintype I] in
theorem combined_charge (F s : Finset I) (S : Occ k) (x h ν a : ℝ) :
    multiCharge F s S x h ν a =
      profile s F (reduced x) * Real.exp (F.card * expense x h ν a - S.card * (a*(1/(2*a)))) := by
  rw [multiCharge,prod_mul_distrib,prod_const,prod_const,← Real.exp_nat_mul,← Real.exp_nat_mul,
    mul_assoc,← Real.exp_add,profile]
  congr 2
  ring

omit [Fintype I] in
theorem block_charge (b : Tile ends n) (s : Finset I) (x h ν a : ℝ)
    (hs : ∀ e ∈ b.used, e ∈ b.odd ↔ e ∈ s) :
    localCharge Tile.used Tile.odd x h ν a b = multiCharge b.used s (sparse b) x h ν a := by
  by_cases he : b.used = ∅
  · rw [Frontier.empty_price he,multiCharge,sparse,if_pos he,b.zone_eq,he]
    simp
  rw [Frontier.active_price (nodup_toList b.used) (toList_toFinset _).symm he,
    combined_charge,sparse,if_neg he,polyCost,fullRate,toList_toFinset,length_toList,
    card_empty,Nat.cast_zero,zero_mul,sub_zero]
  congr 1
  exact prod_congr rfl fun e he => by simp only [hs e he]

theorem layer_charge_eq [NeZero k] (hg : balanced ends g) (hh : g ∈ (tape J A U n).S)
    (ht : t ⊆ marks ends D g) (j : Fin (n+1)) (x h ν a : ℝ) :
    let V := sites (footprint t) j.val
    let F := (read n g j.val).1.1 ∩ touched ends V
    let s := (read n g j.val).1.2 ∩ touched ends V
    layerCharge ends x h ν a t j.val = multiCharge F s (solo ends V F) x h ν a := by
  dsimp only
  rw [layer_band hg hh ht j,multiCharge,← band_sparse hg t j,← band_edges hg ht j,
    prod_biUnion (band_edge_disjoint hg t j),prod_biUnion (band_site_disjoint hg t j),
    ← prod_mul_distrib]
  exact prod_congr rfl fun b hb => block_charge b _ x h ν a (fun _ he => band_sign hg ht j hb he)

end Monitoring.Bond