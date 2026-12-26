import BondMultiCounts
import Mathlib.Data.List.Sort

/-! Sort actual ring labels, keeping multiplicity and a deterministic
order for ties. Clipping affects only times outside the support. -/
noncomputable section
namespace Monitoring.Bond
open Finset MeasureTheory ProbabilityTheory Real
open scoped Classical NNReal
variable {k : ℕ} {T : ℝ}

abbrev Tick (k : ℕ) := Fin k × ℕ

def ticks (z : Clock k) : List (Tick k) :=
  (univ : Finset (Fin k)).toList.flatMap fun i =>
    (List.range (z i).1).map (Prod.mk i)

def tickTime (T : ℝ) (z : Clock k) (b : Tick k) :=
  T * min 1 (max 0 ((z b.1).2 b.2))

def timed (T : ℝ) (z : Clock k) (b : Tick k) := (tickTime T z b,b.1)

def orderedTicks (T : ℝ) (z : Clock k) :=
  (ticks z).insertionSort (fun b c => tickTime T z b ≤ tickTime T z c)

def rings (T : ℝ) (z : Clock k) := (orderedTicks T z).map (timed T z)

theorem tick_measurable (T : ℝ) (b : Tick k) :
    Measurable (fun z : Clock k => tickTime T z b) := by
  unfold tickTime
  fun_prop

theorem tick_bounds (hT : 0 ≤ T) (z : Clock k) (b : Tick k) :
    0 ≤ tickTime T z b ∧ tickTime T z b ≤ T := by
  refine ⟨mul_nonneg hT (le_min zero_le_one (le_max_left _ _)),?_⟩
  exact mul_le_of_le_one_right hT (min_le_left _ _)

theorem mem_tick (T : ℝ) (z : Clock k) (b : Tick k) :
    b ∈ orderedTicks T z ↔ b.2 < (z b.1).1 := by
  rcases b with ⟨i,j⟩
  simp [orderedTicks,ticks,List.mem_insertionSort,List.mem_flatMap]

theorem rings_length (T : ℝ) (z : Clock k) :
    (rings T z).length = number z := by
  simp only [rings,List.length_map,orderedTicks,List.length_insertionSort,ticks,
    List.length_flatMap,Function.comp_def]
  simp [sum_map_toList,number,Function.comp_def]

theorem rings_sites (T : ℝ) (z : Clock k) :
    ((rings T z).map Prod.snd).toFinset = sitesHit z := by
  ext i
  rw [hit_set]
  simp only [List.mem_toFinset,rings,List.map_map,List.mem_map,mem_tick,Function.comp_apply,timed]
  constructor
  · rintro ⟨⟨j,n⟩,hn,rfl⟩
    exact Nat.zero_lt_of_lt hn
  intro hi
  exact ⟨(i,0),hi,rfl⟩

theorem rings_sorted (T : ℝ) (z : Clock k) :
    (rings T z).Pairwise (fun b c => b.1 ≤ c.1) := by
  let R := fun b c => tickTime T z b ≤ tickTime T z c
  haveI : IsTotal (Tick k) R := ⟨fun _ _ => le_total _ _⟩
  haveI : IsTrans (Tick k) R := ⟨fun _ _ _ => le_trans⟩
  rw [rings,List.pairwise_map]
  exact List.sorted_insertionSort R (ticks z)

theorem rings_bounds (hT : 0 ≤ T) (z : Clock k) (b : ℝ × Fin k) (hb : b ∈ rings T z) :
    0 ≤ b.1 ∧ b.1 ≤ T := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  exact tick_bounds hT z c

end Monitoring.Bond
