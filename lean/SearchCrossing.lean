import SearchOccupied
import GraphCount

/-! Sum the charges over the first occupied boundary bond and time.
A component is counted once regardless of its two endpoint labels.
A search that starts at a specified vertical port instead gives the
initial-time term. -/
noncomputable section
namespace Monitoring
open Finset Search Search.Ports

variable {C H P E : Type*} [Fintype H] {s : Finset C} {w w' : C → ℝ} {b d : ℝ}

def Rooted.below (r : Rooted H s w b) (hw : ∀ c ∈ s, w' c ≤ w c) :
    Rooted H s w' b :=
  ⟨r.root,r.rest,r.first,r.price,r.depth,r.nonneg,r.initial,r.budget,r.bounded,r.done,
    fun c hc => (hw c hc).trans (r.pay c hc)⟩

namespace Search.Ports
variable [DecidableEq H] [DecidableEq P] [Inhabited H] [DecidableEq E]
    {A : Ports H P} {p : H → ℝ} {cut : Finset E} {M : ℕ} {side : Finset ℕ}

structure Crossings (D : Occupied A s) (p : H → ℝ) (cut : Finset E) (M : ℕ) where
  edge : C → E
  time : C → ℕ
  test : E → ℕ → H → Prop
  cross : ∀ c ∈ s, edge c ∈ cut
  valid : ∀ c ∈ s, time c < M
  uses : ∀ c ∈ s, ∃ a ∈ D.parts c, test (edge c) (time c) a
  enough : ∀ c ∈ s, time c + 1 ≤ (D.parts c).card
  first : ∀ e ∈ cut, ∀ t ∈ range M, mass p (test e t) ≤ 1449/2000

namespace Crossings
variable {D : Occupied A s} (R : Crossings D p cut M)

def restart (hp : Rates A p)
    (hw : ∀ c ∈ s, w c ≤ (20/21:ℝ)^(D.parts c).card * D.value p c)
    (e : E) (he : e ∈ cut) (t : ℕ) (ht : t ∈ range M) :
    Rooted H ((s.filter (fun c => R.edge c = e)).filter (fun c => R.time c = t))
      w ((2/(20/21)*((69/269)/(1-69/269))) * (20/21)^(t+1)) := by
  let S := (s.filter (fun c => R.edge c = e)).filter (fun c => R.time c = t)
  have sub : S ⊆ s := fun _ hc => (mem_filter.mp (mem_filter.mp hc).1).1
  have hit : ∀ c ∈ S, ∃ i ∈ D.parts c, R.test e t i := by
    intro c hc
    rw [← (mem_filter.mp (mem_filter.mp hc).1).2,← (mem_filter.mp hc).2]
    exact R.uses c (sub hc)
  let r : Rooted H S (D.value p) (1449/2000) :=
    ledger (parts:=D.parts) (A:=A) (start:=R.test e t)
      (fun c hc => D.good c (sub hc)) hit
      (D.unique.mono (show (↑S : Set C) ⊆ ↑s from fun _ hc => sub hc))
      hp.nonneg (R.first e he t ht) hp.leg (fun _ _ => le_rfl)
  rw [show (2/(20/21)*((69/269)/(1-69/269)) : ℝ) = 1449/2000 by norm_num,mul_comm]
  apply (r.scale (d:=(20/21)^(t+1)) (by positivity)).below
  intro c hc
  apply (hw c (sub hc)).trans
  apply mul_le_mul_of_nonneg_right _ (D.value_nn hp.nonneg _)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [← (mem_filter.mp hc).2]
  exact R.enough c (sub hc)

include R in
def anchors (hp : Rates A p) (src : C → ℕ) (hs : ∀ c ∈ s, src c ∈ side)
    (hw : ∀ c ∈ s, w c ≤ (20/21:ℝ)^(D.parts c).card * D.value p c)
    (hn : ∀ c ∈ s, 0 ≤ w c) : Anchors C H E side cut (20/21) (69/269) :=
  ⟨s,src,R.edge,R.time,M,w,hs,R.cross,R.valid,hn,R.restart hp hw⟩

include R in
theorem total (hp : Rates A p)
    (hw : ∀ c ∈ s, w c ≤ (20/21:ℝ)^(D.parts c).card * D.value p c) :
    ∑ c ∈ s, w c ≤ cut.card * (1449/100) := by
  rw [show (1449/100:ℝ) = boundaryPrice (20/21) (69/269) by
    norm_num [boundaryPrice]]
  exact boundary_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cut M R.edge R.time R.cross R.valid (R.restart hp hw)

end Crossings

end Search.Ports
end Monitoring