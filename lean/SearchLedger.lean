import SearchPorts

/-! A single incident-label bound at each port suffices at every
continuation. An exploration need not pay for matching or closing a
previously specified vertical edge. -/
noncomputable section
namespace Monitoring.Search.Ports
open Finset
variable {H C P : Type*} [DecidableEq H] [DecidableEq P] [Fintype H]
    {s : Finset C} {parts : C → Finset H} {A : Ports H P}
    {start : H → Prop} {B : ℝ} {p : H → ℝ} {w : C → ℝ}

open scoped Classical in
def mass (p : H → ℝ) (test : H → Prop) := ∑ a, if test a then p a else 0

omit [DecidableEq H] in
theorem mass_bound (hp : ∀ a, 0 ≤ p a) {test test' : H → Prop}
    (h : ∀ a, test a → test' a) : mass p test ≤ mass p test' := by
  classical
  unfold mass
  refine sum_le_sum fun a _ => ?_
  by_cases ha : test a
  · simp [ha,h a ha]
  by_cases hb : test' a <;> simp [ha,hb,hp]

theorem port_budget (hp : ∀ a, 0 ≤ p a)
    (h : ∀ j, mass p (fun a => j ∈ A.gives a) ≤ 1)
    {u : Finset H} (hu : u.Nonempty) :
    ∑ a, tariff (A.permit start) p u a ≤ 1 := by
  classical
  rcases (A.waiting u).eq_empty_or_nonempty with he|he
  · have hh (a : H) : ¬ A.permit start u a := by
      rw [permit, if_neg hu.ne_empty]
      rintro ⟨hn,_⟩
      exact hn.ne_empty he
    simp [tariff,hh]
  change mass p (A.permit start u) ≤ 1
  apply le_trans _ (h (Classical.choose he))
  apply mass_bound hp
  intro a ha
  rw [permit,if_neg hu.ne_empty] at ha
  obtain ⟨_,ha⟩ := ha
  exact ha

variable [Inhabited H]

def ledger (hc : ∀ c ∈ s, A.Complete (parts c))
    (hs : ∀ c ∈ s, ∃ a ∈ parts c, start a)
    (he : Set.InjOn parts ↑s)
    (hp : ∀ a, 0 ≤ p a)
    (h0 : mass p start ≤ B)
    (h1 : ∀ j, mass p (fun a => j ∈ A.gives a) ≤ 1)
    (hw : ∀ c ∈ s, w c ≤ ∏ a ∈ parts c, p a) : Rooted H s w B := by
  refine (searchable hc hs he).ledger hp ?_ (fun _ hu => port_budget hp h1 hu) hw
  change mass p (A.permit start ∅) ≤ B
  have hh : A.permit start ∅ = start := by
    funext a
    simp [permit]
  rwa [hh]

theorem component_sum (hc : ∀ c ∈ s, A.Complete (parts c))
    (hs : ∀ c ∈ s, ∃ a ∈ parts c, start a)
    (he : Set.InjOn parts ↑s)
    (hp : ∀ a, 0 ≤ p a)
    (h0 : mass p start ≤ B)
    (h1 : ∀ j, mass p (fun a => j ∈ A.gives a) ≤ 1)
    (hw : ∀ c ∈ s, w c ≤ ∏ a ∈ parts c, p a) :
    ∑ c ∈ s, w c ≤ B :=
  (ledger hc hs he hp h0 h1 hw).bound

end Monitoring.Search.Ports