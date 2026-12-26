import SearchReroot
import BondLimitSelection

/-! A single sitewise selection rule supplies both the incoming and
outgoing leg counts. Paths may reach the same edge set through
different sites, but the block key does not store a discovery site. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Bond
variable {E V H P : Type*} [DecidableEq E] [DecidableEq V]
    {ends : E → Finset V} {v : V}
    {edge sig : H → Finset E} {mask : H → Finset V} {U : Finset H}

def incidentSign (ends : E → Finset V) (x : V) (t s : Finset E) :=
  ∏ e ∈ t, edgeSign (fun e => decide (x ∈ ends e)) e (decide (e ∈ s))

def bit (x : V) (s : Finset V) := character (decide (x ∈ s))

omit [DecidableEq E] in
theorem bit_equal {s t : Finset V} (h : bit v s = bit v t) : v ∈ s ↔ v ∈ t := by
  by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> norm_num [bit,character,hs,ht] at h ⊢

structure Blocks (ends : E → Finset V) (edge sig : H → Finset E) (mask : H → Finset V) where
  anchor : H → V
  lower : H → Finset V
  level : H → ℕ
  attached : ∀ i, Reached ends {anchor i} (edge i)
  upper_in : ∀ i, mask i ⊆ {anchor i} ∪ (edge i).biUnion ends
  lower_in : ∀ i, lower i ⊆ {anchor i} ∪ (edge i).biUnion ends
  support : ∀ i, sig i ⊆ edge i
  select : ∀ i x, bit x (mask i) = bit x (lower i) * incidentSign ends x (edge i) (sig i)
  key : ∀ i j, level i = level j → edge i = edge j → sig i = sig j →
    mask i = mask j → (edge i = ∅ → anchor i = anchor j) → i = j

namespace Blocks
variable (S : Blocks ends edge sig mask)

def sites (i : H) := {S.anchor i} ∪ (edge i).biUnion ends

theorem support_at {i : H} (h : v ∈ S.sites i) :
    S.sites i = {v} ∪ (edge i).biUnion ends := by
  by_cases he : edge i = ∅
  · have hh : v = S.anchor i := by simpa [sites,he] using h
    rw [hh]
    rfl
  exact ((S.attached i).same_support he).trans (((S.attached i).reroot h).same_support he).symm

theorem signed {n : ℕ} (hv : ∀ i ∈ U, v ∈ S.sites i)
    (hl : ∀ i ∈ U, S.level i = n) : Signed ends v U edge sig mask := by
  refine ⟨fun i hi => (S.attached i).reroot (hv i hi),?_,fun i _ => S.support i,?_⟩
  · intro i hi
    rw [← S.support_at (hv i hi)]
    exact S.upper_in _
  intro i hi j hj he
  obtain ⟨ha,hb,hc⟩ : edge i = edge j ∧ sig i = sig j ∧ mask i = mask j := by
    simpa only [Prod.mk.injEq] using he
  apply S.key i j ((hl i hi).trans (hl j hj).symm) ha hb hc
  intro h0
  have hs : v = S.anchor i := by simpa [sites,h0] using hv i hi
  have ht : v = S.anchor j := by simpa [sites,← ha,h0] using hv j hj
  exact hs.symm.trans ht

theorem leg {n : ℕ} {up : Bool} (hl : ∀ i ∈ U, S.level i = n)
    (h : ∀ i ∈ U, v ∈ if up then mask i else S.lower i) :
    Signed ends v U edge sig mask ∧ Fixed v U edge sig mask := by
  constructor
  · apply S.signed (n:=n) _ hl
    intro i hi
    cases up
    · exact S.lower_in i (h i hi)
    exact S.upper_in i (h i hi)
  intro i hi j hj he hs
  cases up
  · have hu : v ∈ S.lower i := h i hi
    have hv : v ∈ S.lower j := h j hj
    apply bit_equal
    rw [S.select,S.select,he,hs]
    simp only [bit,hu,hv]
  exact iff_of_true (h i hi) (h j hj)

variable [DecidableEq P] [Fintype H] {A : Ports H P}

def feeds (A : Ports H P) : Prop :=
  ∀ j, ∃ (v : V) (n : ℕ) (up : Bool), ∀ i, j ∈ A.gives i →
    S.level i = n ∧ v ∈ if up then mask i else S.lower i

theorem supplies (h : S.feeds A) (j : P) :
    ∃ v, Signed ends v (univ.filter (fun i => j ∈ A.gives i)) edge sig mask ∧
      Fixed v (univ.filter (fun i => j ∈ A.gives i)) edge sig mask := by
  obtain ⟨v,n,up,he⟩ := h j
  exact ⟨v,S.leg (n:=n) (up:=up) (fun i hi => (he i (mem_filter.mp hi).2).1)
    (fun i hi => (he i (mem_filter.mp hi).2).2)⟩

end Blocks
end Monitoring.Frontier