import BondMultiUniversal

/-! Untruncated graph distance, including disconnected graphs. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

open Filter Topology
variable {β : ℝ}

namespace Row

def reaches (m n : ℕ) (ends : I → Occ (m+n)) (i : Fin m) (d : ℕ) :=
  ∃ j : Fin n, Path ends (j.natAdd m) (i.castAdd n) d

def price (m n : ℕ) (ends : I → Occ (m+n)) (β : ℝ) (i : Fin m) : ℝ :=
  if h : ∃ d, reaches m n ends i d then
    shell (exponent β) (signedDiscount ^ Nat.find h) else 0

omit [DecidableEq I] [Fintype I] [NeZero (m+n)] in
theorem price_limit (hb : 0 < β) (i : Fin m) :
    Tendsto (fun B => shell (exponent β) (signedDiscount ^ depth m n ends B i.val))
      atTop (𝓝 (price m n ends β i)) := by
  simp only [depth_at,price]
  split
  next h =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.find h)] with B hB
    have hd : distance m n ends B (i.castAdd n) = Nat.find h := by
      apply le_antisymm
      · exact distance_min (Or.inr (Nat.find_spec h))
      rcases distance_spec (ends:=ends) (B:=B) (i.castAdd n) with he|he
      · rwa [he]
      exact Nat.find_min' h he
    rw [hd]
  next h =>
    have hr := ratio_le hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2.2) ?_ ?_
    · intro B
      have hz : 0 < signedDiscount := by norm_num [signedDiscount]
      unfold shell
      split <;> positivity
    intro B
    rcases distance_spec (ends:=ends) (B:=B) (i.castAdd n) with he|he
    · dsimp only
      rw [he]
      exact shell_le_ratio hb _
    exact (h ⟨_,he⟩).elim

end Row

def graphPrice (m n : ℕ) (ends : I → Occ (m+n)) (β : ℝ) :=
  Monitoring.coefficient β *
    (exponent β * (perimeter m n ends * (1449/100)) +
      (1-exponent β) * ∑ i : Fin m, Row.price m n ends β i)

omit [DecidableEq I] [NeZero (m+n)] in
theorem at_infinity (hb : 0 < β) (a t : ℝ) :
    Tendsto (fun B => elapsedCost m n ends B β a t) atTop
      (𝓝 (graphPrice m n ends β +
        timeConstant β * ((m+n:ℕ):ℝ) * exp (-scaleDecay β a*t))) := by
  have hs := tendsto_finset_sum univ fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    Row.price_limit (ends:=ends) hb i
  simp only [elapsedCost,spatialCost,graphPrice,← Fin.sum_univ_eq_sum_range]
  exact (((hs.const_mul _).const_add _).const_mul _).add_const _

omit [DecidableEq I] in
theorem price_half (m n : ℕ) (ends : I → Occ (m+n)) :
    graphPrice m n ends (1/2) = perimeter m n ends * (1449/100) := by
  have h1 : exponent (1/2) = 1 := by norm_num [exponent]
  have hc : Monitoring.coefficient (1/2) = 1 := by
    norm_num [Monitoring.coefficient,prefactor,h1]
  simp only [graphPrice,hc,h1,one_mul,sub_self,zero_mul,add_zero]

omit [DecidableEq I] in
theorem price_all (m : ℕ) (ends : I → Occ (m+0)) (β : ℝ) :
    graphPrice m 0 ends β = 0 := by
  have hn (i : Fin m) : ¬ ∃ d, Row.reaches m 0 ends i d := by
    rintro ⟨_,j,_⟩
    exact Fin.elim0 j
  have hp : boundaryEdges ends (Row.paint m 0) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨_,v,_,w,_,hv⟩ := mem_filter.mp he
    exact hv (by simp [Row.paint])
  simp [graphPrice,perimeter,hp,Row.price,hn]

end Monitoring.Bond
