import RefineDyadic

/-! # Concatenation and restriction of grids -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v : ℝ} {s : ℕ → ℝ}

def localCost (D : J → Channel k) (a b u v : ℝ) :=
  2 * dim k ^ 2 * ∑ j : J, dim k ^ 2 *
    ((D j).weight * size ((D j).matrix u v - (D j).matrix a b) * (v-u))

def costOn (D : J → Channel k) (a b : ℝ) (t : ℕ → ℝ) (n m : ℕ) :=
  ∑ i ∈ range m, localCost D a b (t (n+i)) (t (n+i+1))

theorem budget_cost (D : J → Channel k) (t : ℕ → ℝ) (n m : ℕ) :
    budget D t n m = costOn D (t n) (t (n+m)) t n m := by
  unfold budget costOn localCost
  rw [← Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  rfl

theorem costOn_append (D : J → Channel k) (u v : ℝ) (t : ℕ → ℝ) (n m l : ℕ) :
    costOn D u v t n (m+l) = costOn D u v t n m + costOn D u v t (n+m) l := by
  simp only [costOn,sum_range_add,add_assoc]

theorem costOn_congr (D : J → Channel k) (u v : ℝ) (h : ∀ i ≤ n+m, s i = t i) :
    costOn D u v s n m = costOn D u v t n m := by
  refine sum_congr rfl fun i hi => ?_
  have hn := mem_range.mp hi
  rw [h (n+i) (by omega),h (n+i+1) (by omega)]

theorem budget_congr (D : J → Channel k) (h : ∀ i ≤ n+m, s i = t i) :
    budget D s n m = budget D t n m := by
  rw [budget_cost,budget_cost,h n (by omega),h (n+m) le_rfl,costOn_congr _ _ _ h]

omit [MeasurableSpace Ω] in
theorem subdivide_cons (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (t : ℕ → ℝ) (n m : ℕ) :
    subdivide D W t n (m+1) =
      fun ω => subdivide D W t (n+1) m ω * Refine.slice D W (t n) (t (n+1)) ω := by
  unfold subdivide reverseTimes
  rw [List.finRange_succ_eq_map,List.reverse_cons,← List.map_reverse,word_append,word_map]
  have he (i : Fin m) : n + i.succ.val = n+1+i.val := by rw [Fin.val_succ]; omega
  simp only [he,Fin.val_zero,add_zero,word,Matrix.mul_one]

omit [MeasurableSpace Ω] in
theorem subdivide_append (D : J → Channel k) (W : J → ℝ → Ω → ℝ)
    (t : ℕ → ℝ) (n m l : ℕ) :
    subdivide D W t n (m+l) =
      fun ω => subdivide D W t (n+m) l ω * subdivide D W t n m ω := by
  induction m generalizing n with
  | zero => rw [zero_add,add_zero]; simp [subdivide,reverseTimes,word]
  | succ m ih =>
    rw [Nat.succ_add,subdivide_cons,subdivide_cons,ih]
    simp only [Matrix.mul_assoc,show n+m.succ = n+1+m by omega]

omit [MeasurableSpace Ω] in
theorem subdivide_congr (D : J → Channel k) (W : J → ℝ → Ω → ℝ)
    (h : ∀ i ≤ n+m, s i = t i) : subdivide D W s n m = subdivide D W t n m := by
  unfold subdivide
  apply congrArg (fun F : Fin m → Ω → Mat k => word F (reverseTimes m))
  funext i
  rw [h (n+i.val) (by omega),h (n+i.val+1) (by omega)]

omit [MeasurableSpace Ω] in
theorem Grid.congr (hg : Grid D W lamp t δ q n K L r) (h : ∀ i ≤ n, s i = t i) :
    Grid D W lamp s δ q n K L r := by
  induction hg with
  | start => exact .start
  | read _ i ih => exact (ih h).read i
  | @cell q n K L r _ m hu ih =>
    have he := (ih (fun i hi => h i (by omega))).cell m
      (by rw [h (n+m) le_rfl,h n (by omega)]; exact hu)
    rw [subdivide_congr D W h,h n (by omega),h (n+m) le_rfl,budget_congr D h] at he
    exact he

end Monitoring.Refine
