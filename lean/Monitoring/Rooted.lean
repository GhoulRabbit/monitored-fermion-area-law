import Monitoring.History
import Monitoring.Layers

open Finset
noncomputable section
namespace Monitoring

/-- Restart a search at a prescribed crossing. The first choice has
    no specified vertical leg and therefore gets its own budget. -/
structure Rooted {C : Type*} (H : Type*) [Fintype H] (s : Finset C)
    (cost : C → ℝ) (B : ℝ) where
  root : C → H
  rest : C → List H
  first : H → ℝ
  price : H → List H → H → ℝ
  depth : ℕ
  nonneg : ∀ h, 0 ≤ first h
  initial : ∑ h, first h ≤ B
  budget : ∀ h, Budget (price h)
  bounded : ∀ c ∈ s, (rest c).length ≤ depth
  done : Terminal s (fun c => root c :: rest c)
  pay : ∀ c ∈ s, cost c ≤ first (root c) * historyMass (rest c) (price (root c))

variable {C H E : Type*} [Fintype H] [Inhabited H] {B q x : ℝ}
  {s : Finset C} {cost : C → ℝ}

theorem Rooted.bound (D : Rooted H s cost B) : ∑ c ∈ s, cost c ≤ B := by
  classical
  rw [← sum_fiberwise s D.root cost]
  refine (sum_le_sum ?_).trans D.initial
  intro j _
  let t := s.filter (fun c => D.root c = j)
  have done : Terminal t D.rest := by
    intro c hc d hd l e
    obtain ⟨cc, cj⟩ := mem_filter.mp hc
    obtain ⟨dd, dj⟩ := mem_filter.mp hd
    apply D.done c cc d dd l
    simp only [List.cons_append, cj, dj, e]
  have pay (c : C) (hc : c ∈ t) :
      cost c ≤ D.first j * historyMass (D.rest c) (D.price j) := by
    obtain ⟨cc, cj⟩ := mem_filter.mp hc
    simpa only [cj] using D.pay c cc
  apply (sum_le_sum pay).trans
  rw [← mul_sum]
  have r := history_bound (D.budget j) D.depth t D.rest done
    (fun c hc => D.bounded c (mem_filter.mp hc).1)
  exact (mul_le_mul_of_nonneg_left r (D.nonneg j)).trans_eq (mul_one _)

def boundaryPrice (q x : ℝ) := 2*x/((1-x)*(1-q))

variable [DecidableEq E]

/-- Charge once per closed component. Its weight may include the
    compensating factor u^distance for its origin on the A side. -/
theorem boundary_bound (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hx' : x < 1)
    (cut : Finset E) (M : ℕ) (edge : C → E) (layer : C → ℕ)
    (cross : ∀ c ∈ s, edge c ∈ cut) (when : ∀ c ∈ s, layer c < M)
    (D : ∀ b ∈ cut, ∀ k ∈ range M, Rooted H
      ((s.filter (fun c => edge c = b)).filter (fun c => layer c = k))
      cost ((2/q * (x/(1-x))) * q^(k+1))) :
    ∑ c ∈ s, cost c ≤ cut.card * boundaryPrice q x := by
  rw [← sum_fiberwise_of_maps_to cross cost]
  have step (b : E) (hb : b ∈ cut) :
      ∑ c ∈ s with edge c = b, cost c ≤ boundaryPrice q x := by
    have within (c : C) (hc : c ∈ s.filter (fun c => edge c = b)) : layer c ∈ range M :=
      mem_range.mpr (when c (mem_filter.mp hc).1)
    rw [← sum_fiberwise_of_maps_to within cost]
    exact (sum_le_sum (fun k hk => (D b hb k hk).bound)).trans (layer_sum hq hq' hx hx' M)
  exact (sum_le_sum step).trans_eq (by simp)
end Monitoring
