import Monitoring.LimitBorn

/-! One spatial row under the law of the limit instrument. The laws of
the finite approximations may have arbitrary total mass. -/
noncomputable section
namespace Monitoring.Approximation
open Matrix Finset Frame Clip Sector Covariance Components
open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder
variable {k m n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    {ξ : Measure Ω}

variable {B : ℕ → Ω → Mat (m+n)} {K : Ω → Mat (m+n)}
    {X : Matrix (Occ (m+n)) E ℂ} {a z q T : ℝ}
    {C F : Type*} [Fintype F] [Inhabited F]

theorem across_continuous (X : Matrix (Occ (m+n)) E ℂ) (i : Mode m) (A : Mat (m+n))
    (hp : 0 < probabilityWeight (A * X)) :
    ContinuousAt (fun M : RecordRows (m+n) => radius (across m n (Matrix.of M * X) i))
      (rowsOf A) := by
  let h := output_continuous X
  have hj (j : Mode n) : ContinuousAt
      (fun M : RecordRows (m+n) => across m n (Matrix.of M * X) i j)
      (rowsOf A) := by
    have hn := (continuous_const (y:=chainMajorana (left m n i) *
      chainMajorana (right m n j))).matrix_mul (h.matrix_mul h.matrix_conjTranspose)
    exact (Complex.continuous_im.comp hn.matrix_trace).continuousAt.div
      (prob_continuous X).continuousAt hp.ne'
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_finset_sum univ fun j _ => (hj j).tendsto.pow 2)

theorem converges.row (h : converges ξ B K) (hk : entrywise K)
    (hb : ∀ r, entrywise (B r)) (hd : Discounts z q) (ht : 0 ≤ T)
    (i : Mode m)
    (hs : ∀ r, spatial C F ξ (fun ω => B r ω * X) z q T i) :
    Integrable (fun ω => radius (across m n (K ω * X) i))
      (bornMeasure ξ (fun ω => K ω * X)) ∧
    (∫ ω, radius (across m n (K ω * X) i) ∂bornMeasure ξ (fun ω => K ω * X)) ≤
      max (z ^ (m - i.1.val)) T :=
  h.born hk hb X (fun A => radius (across m n (A * X) i)) (fun _ => radius_nonneg _)
    (row_meas (hk.product (constant_entries X)) i) (across_continuous X i)
    (le_max_of_le_right ht) (fun r => (hs r).mean ht hd
      ((hb r).product (constant_entries X)))

end Monitoring.Approximation
