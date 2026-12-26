import SearchRecord
import SearchLineLedger
import TwistRooted

/-! A component is identified by the set of its occupied blocks.
A common port bound feeds both the physical rows and the marked
two-copy sum. -/
noncomputable section
namespace Monitoring.Search.Ports
open Finset Twist

variable {C H P : Type*} [DecidableEq H] [DecidableEq P] [Fintype H]
    {A : Ports H P} {p : H → ℝ} {s : Finset C}

structure Rates (A : Ports H P) (p : H → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  leg : ∀ j, mass p (fun i => j ∈ A.gives i) ≤ 1

structure Occupied (A : Ports H P) (s : Finset C) where
  parts : C → Finset H
  good : ∀ c ∈ s, A.Complete (parts c)
  unique : Set.InjOn parts ↑s

namespace Occupied
variable (D : Occupied A s)

def value (p : H → ℝ) (c : C) := ∏ i ∈ D.parts c, p i

omit [Fintype H] in
theorem value_nn (h : ∀ i, 0 ≤ p i) (c : C) : 0 ≤ D.value p c :=
  prod_nonneg fun _ _ => h _

variable [Inhabited H]

def rooted (h : Rates A p) (j : P)
    (edge : ∀ c ∈ s, ∃ i ∈ D.parts c, j ∈ A.gives i) :
    Rooted H s (D.value p) 1 :=
  ledger (start:=fun i => j ∈ A.gives i) D.good edge D.unique
    h.nonneg (h.leg j) h.leg (fun _ _ => le_rfl)

def columns {k M : ℕ} {B : Type*} (h : Rates A p)
    (V : C → Visits k M B) (source : C → ℕ)
    (hs : ∀ c ∈ s, source c ∈ range k) (j : ℕ → P)
    (edge : ∀ c ∈ s, ∃ i ∈ D.parts c, j (source c) ∈ A.gives i) :
    Columns k M B H s := by
  refine ⟨V,D.value p,fun c _ => D.value_nn h.nonneg c,source,hs,?_⟩
  intro t _
  apply ledger (parts:=D.parts) (A:=A) (start:=fun i => j t ∈ A.gives i)
    (fun c hc => D.good c (mem_filter.mp hc).1) _
    (D.unique.mono (show ↑(s.filter (fun c => source c = t)) ⊆ (↑s : Set C) from
      fun _ hc => (mem_filter.mp hc).1))
    h.nonneg (h.leg (j t)) h.leg (fun _ _ => le_rfl)
  intro c hc
  obtain ⟨hs',eq⟩ := mem_filter.mp hc
  rw [← eq]
  exact edge c hs'

end Occupied

open Frontier
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {edge sig : H → Finset E} {mask : H → Finset V}
    {Δ : ℕ} {a h ν : ℝ}

omit [DecidableEq H] in
theorem Rates.of_graph (g : FullGrid ends Δ edge sig mask A p a h ν) : Rates A p :=
  ⟨g.nonneg,g.port⟩

omit [DecidableEq H] in
theorem Rates.of_chain (g : LineGrid ends edge sig mask A p a h ν) : Rates A p :=
  ⟨g.nonneg,g.port⟩

end Monitoring.Search.Ports