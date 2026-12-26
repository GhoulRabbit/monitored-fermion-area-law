import RefinePartition

/-! # Extending a grid by the dyadic children of a given interval -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {s : ℕ → ℝ}

def levels (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0,u,v => f u v
  | n+1,u,v => levels f n u (mid u v) + levels f n (mid u v) v

theorem mid_bounds (h : u ≤ v) : u ≤ mid u v ∧ mid u v ≤ v := by
  unfold mid
  constructor <;> linarith

theorem half_left (u v : ℝ) : mid u v - u = (v-u)/2 := by unfold mid; ring
theorem half_right (u v : ℝ) : v - mid u v = (v-u)/2 := by unfold mid; ring

theorem local_zero (D : J → Channel k) (a b u : ℝ) : localCost D a b u u = 0 :=
  by simp [localCost]

omit [MeasurableSpace Ω] in
theorem slice_zero (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u : ℝ) :
    Refine.slice D W u u = fun _ => 1 := by
  unfold Refine.slice
  induction order J with
  | nil => rfl
  | cons j l ih =>
    simp only [word,ih]
    simp only [Channel.pulse,sub_self,raw_zero ((D j).coeff u u).right,Matrix.one_mul]

omit [MeasurableSpace Ω] in
theorem extend_grid (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (a b : ℝ)
    (l : ℕ) (h : u ≤ v) (ht : t n = u) (hs : ∀ i < n, t i < t (i+1)) :
    ∃ (s : ℕ → ℝ) (m : ℕ), (∀ i ≤ n, s i = t i) ∧ s (n+m) = v ∧
      (∀ i < n+m, s i < s (i+1)) ∧
      subdivide D W s n m = dyadic D W l u v ∧
      costOn D a b s n m = levels (localCost D a b) l u v := by
  induction l generalizing n t u v with
  | zero =>
    rcases h.eq_or_lt with huv|huv
    · subst v
      exact ⟨t,0,fun _ _ => rfl,ht,hs,by
        rw [dyadic,slice_zero]
        rfl,by simp [levels,costOn,local_zero]⟩
    let s := fun i => if i ≤ n then t i else v
    have he (i : ℕ) (hi : i ≤ n) : s i = t i := if_pos hi
    have h1 : s n = u := (he n le_rfl).trans ht
    have h2 : s (n+1) = v := if_neg (by omega)
    refine ⟨s,1,he,h2,?_,?_,?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst i
        rwa [h1,h2]
      rw [he i (by omega),he (i+1) (by omega)]
      exact hs i (by omega)
    · rw [subdivide_cons,dyadic,h1,h2]
      simp [subdivide,reverseTimes,word]
    · simp only [costOn,sum_range_one,add_zero,h1,h2,levels]
  | succ l ih =>
    obtain ⟨hx,hy⟩ := mid_bounds h
    obtain ⟨s,m,he,hv,hs',ha,hb⟩ := ih hx ht hs
    obtain ⟨z,j,hz,hv',hs'',ha',hb'⟩ := ih hy hv hs'
    refine ⟨z,m+j,fun i hi => (hz i (by omega)).trans (he i hi),?_,?_,?_,?_⟩
    · rwa [← Nat.add_assoc]
    · rwa [← Nat.add_assoc]
    · rw [subdivide_append,subdivide_congr D W hz,ha,ha',dyadic]
    · rw [costOn_append,costOn_congr D a b hz,hb,hb',levels]

end Monitoring.Refine
