import Monitoring.Rooted

open Finset
noncomputable section
namespace Monitoring

/-- A closed component carries one label for its internal source.
    A second exploration, from a crossing edge at a specified layer,
    bounds the sum over these same components without duplicating
    the boundary cost for every possible source. -/
structure Anchors (C H E : Type*) [Fintype H] [DecidableEq E]
    (A : Finset ℕ) (cut : Finset E) (q x : ℝ) where
  all : Finset C
  source : C → ℕ
  edge : C → E
  time : C → ℕ
  M : ℕ
  weight : C → ℝ
  side : ∀ c ∈ all, source c ∈ A
  cross : ∀ c ∈ all, edge c ∈ cut
  valid : ∀ c ∈ all, time c < M
  pos : ∀ c ∈ all, 0 ≤ weight c
  restart : ∀ e ∈ cut, ∀ n ∈ range M, Rooted H
    ((all.filter (fun c => edge c = e)).filter (fun c => time c = n))
    weight ((2/q * (x/(1-x))) * q^(n+1))

namespace Anchors
variable {C H E : Type*} [Fintype H] [DecidableEq E] {A : Finset ℕ}
  {cut : Finset E} {q x : ℝ} (D : Anchors C H E A cut q x)

def bill (i : ℕ) := ∑ c ∈ D.all with D.source c = i, D.weight c

theorem bill_nonneg (i : ℕ) : 0 ≤ D.bill i :=
  sum_nonneg (fun c hc => D.pos c (mem_filter.mp hc).1)

theorem sum_bill [Inhabited H] (hq : 0 < q) (hq' : q < 1)
    (hx : 0 ≤ x) (hx' : x < 1) :
    ∑ i ∈ A, D.bill i ≤ cut.card * boundaryPrice q x := by
  unfold bill
  rw [sum_fiberwise_of_maps_to D.side D.weight]
  exact boundary_bound hq hq' hx hx' cut D.M D.edge D.time D.cross D.valid D.restart

end Anchors

/-- Split a row's grouped estimate. Initial components consume a single
    temporal budget. All others are paid for by a charge from a crossing
    and get the spatial discount of their source. -/
theorem split_price {C : Type*} {s : Finset C} {b g w : C → ℝ}
    {d T a : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ T)
    (money : (∑ c ∈ s, w c) ≤ 1) (paid : (∑ c ∈ s, b c) ≤ a)
    (cost : ∀ c ∈ s, g c ≤ d * b c + T * w c) :
    ∑ c ∈ s, g c ≤ d*a + T := by
  apply (sum_le_sum cost).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left paid hd)
    ((mul_le_mul_of_nonneg_left money ht).trans_eq (mul_one T))

end Monitoring
