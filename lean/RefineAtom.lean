import RefineControl

/-!
# Physical Gaussian atoms with two deterministic coefficient choices

The real parameter a is the Hamiltonian multiplier. The complex w
can be -i for a unitary stochastic pulse, zero for deterministic
evolution or sqrt γ exp(i φ) for a continuous readout.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

structure Spectrum (k : ℕ) (B : ℝ) where
  U : Mat k
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  value : Occ k → ℝ
  bound : ∀ i, |value i| ≤ B

structure Atom (k : ℕ) where
  t : ℝ
  positive : 0 ≤ t
  w : ℂ
  a : ℝ
  B : ℝ
  fine : Spectrum k B
  coarse : Spectrum k B

namespace Atom
variable (s : Atom k)

def first := spectral s.fine.U s.t s.w s.a s.fine.value
def second := spectral s.coarse.U s.t s.w s.a s.coarse.value

def mass := rate s.w s.a s.B * s.B * s.t
def discrepancy := variation s.fine.U s.coarse.U s.t s.w s.a s.B s.fine.value s.coarse.value

theorem mass_nonneg : 0 ≤ s.mass := by
  have hb := (abs_nonneg _).trans (s.fine.bound ∅)
  have ht := s.positive
  unfold mass rate
  positivity

theorem discrepancy_nonneg : 0 ≤ s.discrepancy := by
  have hb := (abs_nonneg _).trans (s.fine.bound ∅)
  have ht := s.positive
  have h₀ := size_nonneg (generator s.fine.U s.fine.value - generator s.coarse.U s.coarse.value)
  unfold discrepancy variation rate
  positivity

theorem same (h : generator s.fine.U s.fine.value = generator s.coarse.U s.coarse.value) :
    s.discrepancy = 0 := by simp [discrepancy,variation,h,size]

theorem near : Near white s.first s.mass :=
  spectral_near s.fine.left s.fine.right s.positive s.w s.a s.fine.bound

theorem paired : Paired white s.first s.second s.discrepancy :=
  spectral_pair s.fine.left s.fine.right s.coarse.left s.coarse.right
    s.positive s.w s.a s.fine.bound s.coarse.bound

end Atom

variable {I : Type*} [Fintype I]

def gaussianLaw (I : Type*) [Fintype I] := Measure.pi fun _ : I => white

def fineWord (G : I → Atom k) := word (coordinate (fun i => (G i).first))
def coarseWord (G : I → Atom k) := word (coordinate (fun i => (G i).second))

def volumeCost (G : I → Atom k) := cost (fun i => (G i).mass)
def controlCost (G : I → Atom k) (l : List I) :=
  2 * dim k ^ 2 * cost (fun i => (G i).discrepancy) l

theorem gaussian_cell {C w : ℝ} (G : I → Atom k) {l r : List I}
    (hn : l.Nodup) (hp : l.Perm r) (hc : volumeCost G l ≤ C*w) :
    Paired (gaussianLaw I) (fineWord G l) (coarseWord G r)
      (cellRate k C*w^2 + controlCost G l) :=
  paired_rate (fun i => (G i).near) (fun i => (G i).mass_nonneg)
    (fun i => (G i).paired) hn hp hc le_rfl

omit [Fintype I] in
theorem control_zero {G : I → Atom k} (l : List I)
    (h : ∀ i ∈ l, generator (G i).fine.U (G i).fine.value =
      generator (G i).coarse.U (G i).coarse.value) :
    controlCost G l = 0 := by
  unfold controlCost cost
  have he : (l.map (fun i => (G i).discrepancy)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,(G i).same (h i (by simp)),zero_add]
      exact ih (fun j hj => h j (List.mem_cons_of_mem i hj))
  rw [he,mul_zero]

end Monitoring.Refine
