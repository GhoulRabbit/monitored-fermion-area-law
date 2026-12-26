import SearchFull

/-! Entry and crossing ledgers now require only incidence, support and
a product bound for each selected component. No separate history
budget or prefix assumption is needed. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports
open scoped Classical

variable {E V H P C : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    [Fintype H] [DecidableEq H] [DecidableEq P] [Inhabited H]
    {ends : E → Finset V} {edge sig : H → Finset E} {mask : H → Finset V}
    {Δ : ℕ} {a h ν : ℝ}
    {A : Ports H P} {s : Finset C} {parts : C → Finset H} {p : H → ℝ} {w : C → ℝ}

structure FullGrid (ends : E → Finset V) (Δ : ℕ) (edge sig : H → Finset E)
    (mask : H → Finset V) (A : Ports H P) (p : H → ℝ) (a h ν : ℝ) : Prop where
  pairs : ∀ e, (ends e).card ≤ 2
  degree : ∀ v, (incident ends v).card ≤ Δ
  bound : 1 ≤ Δ
  h_nn : 0 ≤ h
  noise_nn : 0 ≤ ν
  monitor : 0 < a
  rates : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a
  price : ∀ i, p i ≤ fullBlock edge sig Δ h ν a i
  nonneg : ∀ i, 0 ≤ p i
  leg : ∀ j, ∃ v, Signed ends v (univ.filter (fun i => j ∈ A.gives i)) edge sig mask ∧
    Fixed v (univ.filter (fun i => j ∈ A.gives i)) edge sig mask

omit [DecidableEq H] [Inhabited H] in
theorem FullGrid.port (g : FullGrid ends Δ edge sig mask A p a h ν) (j : P) :
    Ports.mass p (fun i => j ∈ A.gives i) ≤ 1 := by
  obtain ⟨v,hs,hf⟩ := g.leg j
  have hh := (hs.full g.pairs g.degree g.bound g.h_nn g.noise_nn g.monitor g.rates (fun i _ => g.price i)).1 hf
  rw [sum_filter] at hh
  refine le_trans ?_ hh.le
  unfold Ports.mass
  refine sum_le_sum fun i _ => ?_
  by_cases he : j ∈ A.gives i <;> simp [he]

def FullGrid.entry (g : FullGrid ends Δ edge sig mask A p a h ν) (j : P)
    (hc : ∀ c ∈ s, A.Complete (parts c))
    (hs : ∀ c ∈ s, ∃ i ∈ parts c, j ∈ A.gives i)
    (he : Set.InjOn parts ↑s)
    (hw : ∀ c ∈ s, w c ≤ ∏ i ∈ parts c, p i) : Rooted H s w 1 :=
  ledger (start:=fun i => j ∈ A.gives i) hc hs he g.nonneg (g.port j) g.port hw

def FullGrid.crossing (g : FullGrid ends Δ edge sig mask A p a h ν) (start : H → Prop) (v : V)
    (ht : Signed ends v (univ.filter start) edge sig mask)
    (hn : ∀ i, start i → edge i ≠ ∅)
    (hc : ∀ c ∈ s, A.Complete (parts c))
    (hs : ∀ c ∈ s, ∃ i ∈ parts c, start i)
    (he : Set.InjOn parts ↑s)
    (hw : ∀ c ∈ s, w c ≤ ∏ i ∈ parts c, p i) : Rooted H s w (1449/2000) := by
  apply ledger (start:=start) hc hs he g.nonneg _ g.port hw
  have hh := (ht.full g.pairs g.degree g.bound g.h_nn g.noise_nn g.monitor g.rates (fun i _ => g.price i)).2
    (fun i hi => hn i (mem_filter.mp hi).2)
  rwa [sum_filter] at hh

end Monitoring.Frontier