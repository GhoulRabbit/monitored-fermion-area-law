import SearchBill

/-! Products of the actual local signed prices for each row.
Only the records in that row occur in the hypotheses. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Components Matrix MeasureTheory Frame Clip Sector Covariance
variable {Ω J C E H P : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq C]
    [Fintype H] [Inhabited H] [DecidableEq H] [DecidableEq P] [DecidableEq E]
    {ξ : Measure Ω} {m n M : ℕ} {B : ℝ} {s : Finset C} {d : ℕ → ℕ}
    {Z : Ω → Matrix (Occ (m+n)) J ℂ} {A : Ports H P}
    {p : H → ℝ} {edge : H → Finset E} {u : Finset H}

def paid (edge : H → Finset E) (p : H → ℝ) (u : Finset H) :=
  ∏ i ∈ u, p i*((20/21:ℝ)^(edge i).card * (20/21))

omit [Fintype H] [Inhabited H] [DecidableEq H] [DecidableEq E] in
theorem paid_nonneg (hp : ∀ i, 0 ≤ p i) :
    0 ≤ paid edge p u :=
  prod_nonneg fun i _ => mul_nonneg (hp i) (by positivity)

omit [DecidableEq E] [DecidableEq C] in
theorem initial_rows (hp : Rates A p) (T : Occupied A s)
    (hl : ∀ c ∈ s, M ≤ (T.parts c).card)
    (h0 : ∃ j, ∀ c ∈ s, ∃ i ∈ T.parts c, j ∈ A.gives i) :
    ∑ c ∈ s, paid edge p (T.parts c) ≤ (20/21:ℝ)^M := by
  obtain ⟨j,hj⟩ := h0
  have hh := (T.rooted hp j hj).bound
  calc
    _ ≤ ∑ c ∈ s, (20/21:ℝ)^M * T.value p c := by
      refine sum_le_sum fun c hc => ?_
      rw [paid,discounts_equal,mul_comm _ (T.value p c)]
      refine mul_le_mul_of_nonneg_left ?_ (T.value_nn hp.nonneg _)
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hl c hc))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hh

omit [DecidableEq E] in
theorem signed_rows (hz : entrywise Z) (hp : Rates A p)
    (D : Occupied A s) (src : C → ℕ) (top : Fin m → Finset C)
    (T : ∀ i, Occupied A (top i))
    (hl : ∀ i, ∀ c ∈ top i, M ≤ ((T i).parts c).card)
    (h0 : ∀ i, ∃ j, ∀ c ∈ top i, ∃ x ∈ (T i).parts c, j ∈ A.gives x)
    (hsrc : ∀ c ∈ s, src c ∈ range m)
    (hs : ∀ i, Disjoint (top i) s)
    (hB : ∑ c ∈ s, (21/20:ℝ)^d (src c) * paid edge p (D.parts c) ≤ B)
    (Y : Mode m → C → Ω → Mat (m+n))
    (hrow : ∀ i : Mode m, rowExpansion ξ Z i
      (top i.1 ∪ s.filter (fun c => src c = i.1.val)) (Y i))
    (ht' : ∀ i : Mode m, ∀ c ∈ top i.1, recordPrice ξ (Y i c)
      (paid edge p ((T i.1).parts c)))
    (hc : ∀ i : Mode m, ∀ c ∈ s, src c = i.1.val →
      recordPrice ξ (Y i c) (paid edge p (D.parts c))) :
    chargedRows ξ Z (fun i => (20/21:ℝ)^d i) ((20/21:ℝ)^M) B := by
  refine charges hz src top hsrc hs _ (fun c _ =>
    mul_nonneg (by positivity) (paid_nonneg hp.nonneg)) hB Y hrow _
      (fun i => initial_rows hp (T i) (hl i) (h0 i)) ht' ?_
  intro i c h e
  have h1 := hc i c h e
  rw [e,← mul_assoc,← mul_pow,show (20/21:ℝ)*(21/20) = 1 by norm_num,one_pow,one_mul]
  exact h1

end Monitoring.Frontier