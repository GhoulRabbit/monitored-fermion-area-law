import RefineAlmost

/-! # Explicit Itô steps on the same Wiener coordinates and clock labels.

The scalar drift of a spectral channel is -|w|² b²/2 - i a b.  Each
channel acts by an affine left-endpoint step.  The channel order agrees
with the physical exponential product. -/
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

def itoDrift (w : ℂ) (a b : ℝ) : ℂ :=
  -(Complex.normSq w : ℂ) * b ^ 2 / 2 - Complex.I * a * b

def itoValue (w : ℂ) (a b t z : ℝ) : ℂ :=
  1 + itoDrift w a b * t + w * b * z

def itoPulse (U : Mat k) (c : Occ k → ℝ) (w : ℂ) (a t z : ℝ) : Mat k :=
  Bond.rotate U (fun i => itoValue w a (c i) t z)

def Channel.euler (P : Channel k) (u v z : ℝ) :=
  itoPulse (P.coeff u v).U (P.coeff u v).value P.w P.a (v-u) z

def eulerSlice (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u v : ℝ) : Ω → Mat k :=
  word (fun j ω => (D j).euler u v (W j v ω - W j u ω)) (order J)

def eulerDyadic (D : J → Channel k) (W : J → ℝ → Ω → ℝ) :
    ℕ → ℝ → ℝ → Ω → Mat k
  | 0,u,v => eulerSlice D W u v
  | n+1,u,v => fun ω => eulerDyadic D W n (mid u v) v ω * eulerDyadic D W n u (mid u v) ω

def eulerRun (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (n : ℕ) (T : ℝ) : ℕ → ℝ → List (ℝ × Fin k) → Ω → Mat k
  | _,u,[] => eulerDyadic D W n u T
  | q,u,(v,i)::l => fun ω => eulerRun D W lamp n T (q+1) v l ω *
      (Bond.jump i (lamp q ω) * eulerDyadic D W n u v ω)

def eulerTrajectory (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (l : List (ℝ × Fin k)) (n : ℕ) := eulerRun D W lamp n T 0 0 l

def eulerCost (D : J → Channel k) := dim k ^ 2 * (dim k ^ 2 * ∑ j, 4 * (D j).bound ^ 2)

def err (D : J → Channel k) (T : ℝ) (l : ℕ) :=
  Real.exp (eulerCost D * mesh T l * T) - 1

theorem err_tendsto (D : J → Channel k) (T : ℝ) : Tendsto (err D T) atTop (𝓝 0) := by
  simpa [err] using ((((mesh_small T).const_mul (eulerCost D)).mul_const T).rexp.sub_const 1)


end Monitoring.Refine
