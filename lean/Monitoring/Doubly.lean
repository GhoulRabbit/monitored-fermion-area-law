import Monitoring.BinaryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

noncomputable section
namespace Monitoring
open Finset
variable {D : Type*} [Fintype D]

/-- Weights in the change from a spectral basis to the physical basis. -/
structure Mixing (w : D → D → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  row : ∀ i, ∑ j, w i j = 1
  col : ∀ j, ∑ i, w i j = 1

theorem Mixing.diagonal {w : D → D → ℝ} (m : Mixing w)
    {a : D → ℝ} (ha : ∀ i, 0 ≤ a i)
    {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    (∑ j, (a j)^p) ≤ ∑ i, (∑ j, w i j * a j)^p := by
  calc
    _ = ∑ j, ∑ i, w i j * (a j)^p := by
      refine sum_congr rfl ?_
      intro j _
      rw [← sum_mul, m.col, one_mul]
    _ = ∑ i, ∑ j, w i j * (a j)^p := sum_comm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i _
      have t := (Real.concaveOn_rpow h h').le_map_sum
        (p := a) (w := w i) (fun j _ => m.nonneg i j) (m.row i)
        (fun j _ => show a j ∈ Set.Ici (0:ℝ) from ha j)
      simpa only [smul_eq_mul] using t

/-- The entropy supplied by the eigenvalues of the compressed covariance. -/
def entropy (α : ℝ) (x : D → ℝ) := (1/2 : ℝ) * ∑ j, binary α (x j)

theorem Mixing.entropy_le {w : D → D → ℝ} (m : Mixing w)
    {α : ℝ} (ha : 0 < α) {x b : D → ℝ}
    (spec : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (diag : ∀ i, ∑ j, w i j * (x j * (1-x j)) = (b i / 2) ^ 2) :
    entropy α x ≤ (prefactor α / 2) * ∑ i, (b i / 2) ^ (exponent α) := by
  obtain ⟨hd, hd'⟩ := exponent_mem ha
  have t := m.diagonal (a := fun j => x j * (1-x j))
    (fun i => mul_nonneg (spec i).1 (sub_nonneg.mpr (spec i).2))
    (show 0 ≤ exponent α / 2 by linarith) (by linarith)
  have down (i : D) : ((b i / 2) ^ (2:ℕ)) ^ (exponent α / 2) =
      (b i / 2) ^ exponent α := by
    have e : 0 ≤ b i / 2 := div_nonneg (hb i) (by norm_num)
    rw [← Real.rpow_natCast_mul e]
    norm_num
    rw [show 2 * (exponent α / 2) = exponent α by ring]
  simp_rw [diag, down] at t
  unfold entropy
  calc
    _ ≤ (1/2 : ℝ) * ∑ j, prefactor α * ((x j * (1-x j)) ^ (exponent α / 2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        binary_bound ha (spec i).1 (spec i).2) (by norm_num)
    _ = prefactor α / 2 * ∑ j, (x j * (1-x j)) ^ (exponent α / 2) := by
      rw [← mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (div_nonneg (prefactor_pos ha).le (by norm_num))
end Monitoring
