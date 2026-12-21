import Monitoring.Row

open Finset
noncomputable section
namespace Monitoring

variable {C H : Type*} [Fintype H]

/-- A history records successive choices in an exploration. The next
    weights may depend on everything seen so far. -/
def historyMass : List H → (List H → H → ℝ) → ℝ
  | [], _ => 1
  | a :: l, w => w [] a * historyMass l (fun r => w (a :: r))

structure Budget (w : List H → H → ℝ) : Prop where
  nonneg : ∀ r a, 0 ≤ w r a
  total : ∀ r, ∑ a, w r a ≤ 1

variable {w : List H → H → ℝ}

theorem Budget.next (h : Budget w) (a : H) :
    Budget (fun r => w (a::r)) := ⟨fun r => h.nonneg (a::r), fun r => h.total (a::r)⟩

theorem Budget.path (h : Budget w) (l : List H) : 0 ≤ historyMass l w := by
  induction l generalizing w with
  | nil => exact zero_le_one
  | cons a l ih => exact mul_nonneg (h.nonneg [] a) (ih (h.next a))

def Terminal (s : Finset C) (code : C → List H) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, ∀ t, code c ++ t = code d → c = d

omit [Fintype H] in
theorem terminal_empty (s : Finset C) (code : C → List H) (done : Terminal s code)
    (c : C) (hc : c ∈ s) (e : code c = []) :
    ∑ d ∈ s, historyMass (code d) w ≤ 1 := by
  classical
  have hs : s = {c} := by
    ext d
    rw [mem_singleton]
    exact ⟨fun hd => (done c hc d hd (code d) (by simp [e])).symm,
      fun ed => ed.symm ▸ hc⟩
  rw [hs, sum_singleton, e, historyMass]

/-- The total weight of complete histories is at most one. No choice
    is paid twice when the queue encounters a previously visited cell. -/
theorem history_bound [Inhabited H] (h : Budget w) (N : ℕ)
    (s : Finset C) (code : C → List H) (done : Terminal s code)
    (bounded : ∀ c ∈ s, (code c).length ≤ N) :
    ∑ c ∈ s, historyMass (code c) w ≤ 1 := by
  classical
  induction N generalizing s w code with
  | zero =>
    rcases s.eq_empty_or_nonempty with hs | ⟨c,hc⟩
    · simp [hs]
    exact terminal_empty s code done c hc
      (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (bounded c hc)))
  | succ N ih =>
    by_cases stop : ∃ c ∈ s, code c = []
    · obtain ⟨c, hc, e⟩ := stop
      exact terminal_empty s code done c hc e
    let start := fun c => (code c).headD default
    let tail := fun c => (code c).tail
    let S := fun a => s.filter (fun c => start c = a)
    have whole (c : C) (hc : c ∈ s) : code c = start c :: tail c := by
      have ne : code c ≠ [] := fun e => stop ⟨c,hc,e⟩
      unfold start tail
      cases e : code c with
      | nil => exact (ne e).elim
      | cons a l => rfl
    have first (a : H) (c : C) (hc : c ∈ S a) : code c = a :: tail c := by
      exact (whole c (mem_filter.mp hc).1).trans
        (congrArg (fun b => b :: tail c) (mem_filter.mp hc).2)
    have branch (a : H) : ∑ c ∈ S a, historyMass (code c) w ≤ w [] a := by
      have hd : Terminal (S a) tail := by
        intro c hc d hd t ht
        apply done c (mem_filter.mp hc).1 d (mem_filter.mp hd).1 t
        rw [first a c hc, first a d hd, List.cons_append, ht]
      have hl (c : C) (hc : c ∈ S a) : (tail c).length ≤ N := by
        have v := bounded c (mem_filter.mp hc).1
        rw [first a c hc, List.length_cons] at v
        exact Nat.le_of_succ_le_succ v
      have v := ih (h.next a) (S a) tail hd hl
      calc
        _ = ∑ c ∈ S a, w [] a * historyMass (tail c) (fun r => w (a::r)) :=
          sum_congr rfl fun c hc => by rw [first a c hc, historyMass]
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left v (h.nonneg [] a)).trans_eq (mul_one _)
    calc
      _ = ∑ a, ∑ c ∈ S a, historyMass (code c) w := by
        unfold S
        simp_rw [sum_filter]
        rw [sum_comm]
        simp
      _ ≤ ∑ a, w [] a := sum_le_sum fun a _ => branch a
      _ ≤ 1 := h.total []
end Monitoring
