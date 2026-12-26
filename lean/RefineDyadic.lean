import RefineGrid

/-! # Actual dyadic products cut at clock times -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}

def mid (u v : ℝ) := (u+v)/2

def dyadic (D : J → Channel k) (W : J → ℝ → Ω → ℝ) :
    ℕ → ℝ → ℝ → Ω → Mat k
  | 0,u,v => Refine.slice D W u v
  | n+1,u,v => fun ω => dyadic D W n (mid u v) v ω * dyadic D W n u (mid u v) ω

def run (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (n : ℕ) (T : ℝ) : ℕ → ℝ → List (ℝ × Fin k) → Ω → Mat k
  | _,u,[] => dyadic D W n u T
  | q,u,(v,i)::l => fun ω => run D W lamp n T (q+1) v l ω *
      (Bond.jump i (lamp q ω) * dyadic D W n u v ω)

def trajectory (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (l : List (ℝ × Fin k)) (n : ℕ) := run D W lamp n T 0 0 l

def Ordered (u T : ℝ) (l : List (ℝ × Fin k)) :=
  l.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ a ∈ l, u ≤ a.1 ∧ a.1 ≤ T

theorem Ordered.tail {u v T : ℝ} {i : Fin k} {l : List (ℝ × Fin k)}
    (h : Ordered u T ((v,i)::l)) : u ≤ v ∧ v ≤ T ∧ Ordered v T l := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h.1
  have hp := h.2 (v,i) (by simp)
  exact ⟨hp.1,hp.2,h2,fun a ha => ⟨h1 a ha,(h.2 a (List.mem_cons_of_mem _ ha)).2⟩⟩

def Averaged (D : J → Channel k) : Prop :=
  ∀ j u v, u ≤ v →
    (v-u) • (D j).matrix u v =
    (mid u v-u) • (D j).matrix u (mid u v) + (v-mid u v) • (D j).matrix (mid u v) v

omit [Fintype J] in
theorem Stationary.averaged {D : J → Channel k} (h : Stationary D) : Averaged D := by
  intro j u v _
  rw [h j u (mid u v) u v,h j (mid u v) v u v,← add_smul,
    show mid u v-u+(v-mid u v)=v-u by ring]

end Monitoring.Refine
