import RefineEulerEnd

/-! # Simultaneous Euler steps with a single left endpoint for all channels. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ} {rs : List (ℝ × Fin k)}

def simSlice (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u v : ℝ) : Ω → Mat k :=
  fun ω => 1 + ∑ j, ((D j).euler u v (W j v ω - W j u ω) - 1)

def simDyadic (D : J → Channel k) (W : J → ℝ → Ω → ℝ) :
    ℕ → ℝ → ℝ → Ω → Mat k
  | 0,u,v => simSlice D W u v
  | n+1,u,v => fun ω => simDyadic D W n (mid u v) v ω * simDyadic D W n u (mid u v) ω

def simRun (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (n : ℕ) (T : ℝ) : ℕ → ℝ → List (ℝ × Fin k) → Ω → Mat k
  | _,u,[] => simDyadic D W n u T
  | q,u,(v,i)::l => fun ω => simRun D W lamp n T (q+1) v l ω *
      (Bond.jump i (lamp q ω) * simDyadic D W n u v ω)

def simTrajectory (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (l : List (ℝ × Fin k)) (n : ℕ) := simRun D W lamp n T 0 0 l


def fuse (k : ℕ) (a b : ℝ) : ℝ :=
  a + b + dim k^2*b + 2*(a+b) + dim k^2*(3*a*b) + dim k*(2*a*b)

def baseCost (P : Channel k) (T : ℝ) :=
  4 * P.bound^2 * (1+T) + 2 * P.bound

def chainCost (k : ℕ) (f : J → ℝ) : List J → ℝ
  | [] => 0
  | i::l => fuse k (chainCost k f l) (f i)

def simCost (D : J → Channel k) (T : ℝ) :=
  dim k ^ 2 * chainCost k (fun j => baseCost (D j) T) (order J)

def simErr (D : J → Channel k) (T : ℝ) (l : ℕ) :=
  Real.exp (simCost D T * mesh T l * T) - 1

theorem simErr_tendsto (D : J → Channel k) (T : ℝ) : Tendsto (simErr D T) atTop (𝓝 0) := by
  simpa [simErr] using ((((mesh_small T).const_mul (simCost D T)).mul_const T).rexp.sub_const 1)


end Monitoring.Refine
