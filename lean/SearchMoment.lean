import SearchCrossing
import MomentEntropy

/-! The same initial/crossing split controls the entropy exponential
moment. The signed exploration only needs marks for the actually
compatible families, not for arbitrary overlapping components. -/
noncomputable section
namespace Monitoring.Search.Ports
open Finset Real MeasureTheory
open scoped Kronecker

variable {C H P E : Type*} [DecidableEq H] [DecidableEq P] [Fintype H] [Inhabited H]
    [DecidableEq E] {A : Ports H P} {s : Finset C} {p w : H → ℝ} {cut : Finset E}
    {M k : ℕ} {v : C → ℝ}

structure Split (A : Ports H P) (s : Finset C) (p : H → ℝ) (cut : Finset E)
    (M k : ℕ) (v : C → ℝ) where
  rates : Rates A p
  initial : C → Bool
  top : Occupied A (s.filter (fun c => initial c))
  rest : Occupied A (s.filter (fun c => ¬initial c))
  cross : Crossings rest p cut M
  source : C → ℕ
  port : ℕ → P
  hit : ∀ c ∈ s.filter (fun c => initial c), source c ∈ range k
  start : ∀ c ∈ s.filter (fun c => initial c), ∃ x ∈ top.parts c, port (source c) ∈ A.gives x
  visits : ∀ c ∈ s.filter (fun c => initial c), M ≤ (top.parts c).card
  nonneg : ∀ c ∈ s, 0 ≤ v c
  early : ∀ c ∈ s.filter (fun c => initial c),
    v c ≤ (20/21:ℝ)^(top.parts c).card * top.value p c
  late : ∀ c ∈ s.filter (fun c => ¬initial c),
    v c ≤ (20/21:ℝ)^(rest.parts c).card * rest.value p c

namespace Split
variable (W : Split A s p cut M k v)
include W

omit [DecidableEq E] in
theorem initial_mass :
    ∑ c ∈ s.filter (fun c => W.initial c), v c ≤ k * (20/21:ℝ)^M := by
  have hh := W.rates
  rw [← sum_fiberwise_of_maps_to W.hit v]
  calc
    _ ≤ ∑ _i ∈ range k, (20/21:ℝ)^M := by
      apply sum_le_sum
      intro i _
      let S := (s.filter (fun c => W.initial c)).filter (fun c => W.source c = i)
      have sub : S ⊆ s.filter (fun c => W.initial c) := filter_subset _ _
      have hs : ∀ c ∈ S, ∃ x ∈ W.top.parts c, W.port i ∈ A.gives x := by
        intro c hc
        rw [← (mem_filter.mp hc).2]
        exact W.start c (sub hc)
      have h : (∑ c ∈ S, W.top.value p c) ≤ 1 := component_sum
        (parts:=W.top.parts) (A:=A) (start:=fun x => W.port i ∈ A.gives x)
        (fun c hc => W.top.good c (sub hc)) hs
        (W.top.unique.mono (fun _ hc => sub hc)) hh.nonneg (hh.leg _) hh.leg
        (fun _ _ => le_rfl)
      calc
        _ ≤ ∑ c ∈ S, (20/21:ℝ)^M * W.top.value p c := by
          refine sum_le_sum fun c hc => (W.early c (sub hc)).trans ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (W.visits c (sub hc)))
            (W.top.value_nn hh.nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) h
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem marked_mass :
    ∑ c ∈ s, 2*v c ≤ 2*cut.card*(1449/100) + 2*k*(20/21:ℝ)^M := by
  have h := W.cross.total W.rates W.late
  rw [← mul_sum,← sum_filter_add_sum_filter_not s (fun c => W.initial c) v]
  linarith [W.initial_mass]

end Split

variable {Ω D J : Type*} [MeasurableSpace Ω] [DecidableEq C] [Fintype J] [DecidableEq J]
    {l : List C} {ξ : Measure Ω} {a : ℝ} {K : Ω → Operator (Occ k × J)}

theorem Split.exponential (W : Split A l.toFinset p cut M k v)
    (X : Matrix (Occ k) J ℂ) (q : J → Bool)
    (ha : 1/2 ≤ a) (hk : entrywise K) (he : ∀ ω, evenKernel labelParity q (K ω))
    (R : C → Occ k) (S : Finset D) (p : D → Finset C) (s : D → Occ k)
    (hl : l.Nodup)
    (hd : ∀ h ∈ S, ((activeList l (p h)).toFinset : Set C).PairwiseDisjoint R)
    (hu : ∀ h ∈ S, (activeList l (p h)).toFinset.biUnion R = s h)
    (U : D → Ω → DoubleOp (Occ k × (J × Bool)))
    (hist : ∀ ω, keepBit (K ω) ⊗ₖ keepBit (K ω) =
      ∑ h ∈ S, sector (J × Bool) (s h) * U h ω)
    (hb : ∀ t ∈ supported l S p, recordPrice ξ
      (groupedVector R l S p s quarterAngle U (twinned (attachBit labelParity q X)) t)
      (∏ i ∈ t, 2*v i)) :
    let N := fun ω => Monitoring.evolve (K ω) X
    Integrable (fun ω => Real.exp (trajectoryEntropy a (N ω))) (bornMeasure ξ N) ∧
    (∫ ω, Real.exp (trajectoryEntropy a (N ω)) ∂bornMeasure ξ N) ≤
      Real.exp (2*cut.card*(1449/100) + 2*k*(20/21:ℝ)^M) := by
  have h := history_moment_measurable X q ha hk he R l S p s hl hd hu U hist
    (fun c => 2*v c) (fun c hc => mul_nonneg (by norm_num) (W.nonneg c hc)) hb
  exact ⟨h.1,h.2.trans (Real.exp_le_exp.mpr W.marked_mass)⟩

end Monitoring.Search.Ports