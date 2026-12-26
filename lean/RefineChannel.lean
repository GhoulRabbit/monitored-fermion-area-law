import RefineOrder

/-! # Fixed deterministic channels and their local costs -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}

structure Channel (k : ℕ) where
  B : ℝ
  w : ℂ
  a : ℝ
  coeff : ℝ → ℝ → Spectrum k B

namespace Channel
variable (D : Channel k)

def matrix (u v : ℝ) := generator (D.coeff u v).U (D.coeff u v).value

def pulse (u v z : ℝ) :=
  rawPulse (D.coeff u v).U (D.coeff u v).value D.w D.a (v-u) z

def bound := rate D.w D.a D.B * D.B

def weight := rate D.w D.a (2*D.B)

theorem B_nonneg : 0 ≤ D.B := (abs_nonneg _).trans ((D.coeff 0 0).bound ∅)

theorem bound_nonneg : 0 ≤ D.bound := by
  have hb := D.B_nonneg
  unfold bound rate
  positivity

theorem weight_nonneg : 0 ≤ D.weight := by
  have hb := D.B_nonneg
  unfold weight rate
  positivity

end Channel

variable {D : J → Channel k}

def speed (D : J → Channel k) := ∑ j, (D j).bound

def intervalAtoms (D : J → Channel k) (t : ℕ → ℝ) (n m : ℕ)
    (h : ∀ i < n+m, t i < t (i+1)) (p : Fin m × J) : Atom k where
  t := intervalLength t (n+p.1.val)
  positive := sub_nonneg.mpr (h _ (by omega)).le
  w := (D p.2).w
  a := (D p.2).a
  B := (D p.2).B
  fine := (D p.2).coeff (t (n+p.1.val)) (t (n+p.1.val+1))
  coarse := (D p.2).coeff (t n) (t (n+m))

def budget (D : J → Channel k) (t : ℕ → ℝ) (n m : ℕ) :=
  2 * dim k ^ 2 * ∑ i : Fin m, ∑ j : J, dim k ^ 2 *
    ((D j).weight * size ((D j).matrix (t (n+i.val)) (t (n+i.val+1)) -
      (D j).matrix (t n) (t (n+m))) * intervalLength t (n+i.val))

theorem budget_eq (D : J → Channel k) (h : ∀ i < n+m, t i < t (i+1)) :
    budget D t n m = controlCost (intervalAtoms D t n m h) (fineOrder J m) := by
  rw [controlCost,cost_fine]
  rfl

theorem mass_eq (D : J → Channel k) (h : ∀ i < n+m, t i < t (i+1)) :
    volumeCost (intervalAtoms D t n m h) (fineOrder J m) = speed D * (t (n+m) - t n) := by
  rw [volumeCost,cost_fine,← cost_times m t n,cost_all _ (time_nodup m)
    (fun i => by simp [reverseTimes,List.mem_finRange]),Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [speed,Finset.sum_mul]
  rfl

def Stationary (D : J → Channel k) : Prop :=
  ∀ j u v p q, (D j).matrix u v = (D j).matrix p q

theorem budget_zero (h : Stationary D) (t : ℕ → ℝ) (n m : ℕ) :
    budget D t n m = 0 := by
  have he (j : J) (u v p q : ℝ) : (D j).matrix u v - (D j).matrix p q = 0 :=
    sub_eq_zero.mpr (h j u v p q)
  simp only [budget,he]
  simp [size]

/-- Physical product on one interval, latest operation written at the left. -/
def slice (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u v : ℝ) : Ω → Mat k :=
  word (fun j ω => (D j).pulse u v (W j v ω - W j u ω)) (order J)

/-- Chronological product of the finer slices inside a single coarse cell. -/
def subdivide (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (t : ℕ → ℝ) (n m : ℕ) :
    Ω → Mat k :=
  word (fun i : Fin m => slice D W (t (n+i.val)) (t (n+i.val+1))) (reverseTimes m)

def increments (W : J → ℝ → Ω → ℝ) (t : ℕ → ℝ) (n m : ℕ) (ω : Ω) (p : Fin m × J) :=
  normalize (intervalLength t (n+p.1.val))
    (W p.2 (t (n+p.1.val+1)) ω - W p.2 (t (n+p.1.val)) ω)

end Monitoring.Refine
