import Monitoring.ClipMoments

/-! Occupation comparison under the physical law. The remaining probabilistic
inputs are a first moment for the singular ratios and a degree estimate on the
right frame. No entropy comparison or regularity of the inverse ratios is assumed. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset Frame MeasureTheory
variable {m n k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Fintype E] {e b : ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]

def vacuum (m n : ℕ) (b : ℝ) (t : Data (m+n)) :=
  spectralRenyi b (values (slab m n (matrixOf t.1) ∅))

def observed (m n : ℕ) (b : ℝ) (K : Mat (m+n)) (Y : Matrix (Occ (m+n)) E ℂ) :=
  trajectoryEntropy b (block m n (K * Y))

def Measured (P : Measure Ω) (e : ℝ) (K : Ω → Mat k)
    (Y : Matrix (Occ k) E ℂ) (s : Ω → ℝ) (t : Ω → Data k) : Prop :=
  Measurable t ∧
  (∀ᵐ ω ∂P, K ω = (s ω : ℂ) • normal chainMajorana (t ω)) ∧
  (∀ᵐ ω ∂P, 0 < probabilityWeight (K ω * Y)) ∧
  (∫ ω, ∑ i, ratios (t ω) i ∂P) ≤ (k:ℝ)*e ∧
  (∀ I, Integrable (fun ω => broad (t ω) (s ω) Y (K ω) I) P) ∧
  (∀ j ≤ 2*k, (∫ ω, ∑ I : Occ k with I.card = j, broad (t ω) (s ω) Y (K ω) I ∂P)
    ≤ ∑ J : Finset (Mode k) with J.card = j, (1:ℝ))

variable {K : Ω → Mat (m+n)} {Y : Matrix (Occ (m+n)) E ℂ}
  {s : Ω → ℝ} {t : Ω → Data (m+n)}

def Measured.data (hb : 0 < b) (hu : b ≤ 1/2) (he : 0 < e) (he' : e ≤ 1)
    (h : Measured P e K Y s t) :
    Occupations (Fin (m+n)) P b e (fun ω => observed m n b (K ω) Y)
      (fun ω => vacuum m n b (t ω)) := by
  have ht := h.1
  have eq := h.2.1
  have hp := h.2.2.1
  have hq := h.2.2.2.2.1
  let q := fun ω => broad (t ω) (s ω) Y (K ω)
  have fin := tilt_integrable q hq e
  have low : ∀ᵐ ω ∂P, e^(m+n) ≤ tilted (q ω) e := by
    filter_upwards [eq,hp] with ω hw hv using tilt_lower he he' hw hv
  have cost : ∀ᵐ ω ∂P,
      0 < loss b (probabilities (t ω).1 (normalize (K ω * Y))) ∧
      observed m n b (K ω) Y ≤ vacuum m n b (t ω) +
        Real.log (loss b (probabilities (t ω).1 (normalize (K ω * Y)))) / (1-b) := by
    filter_upwards [hp] with ω hv using physical_cost hb hu (t ω).1 hv
  refine {
    r := fun ω => ratios (t ω)
    p := fun ω => probabilities (t ω).1 (normalize (K ω * Y))
    q := q
    identity := ?_
    ratios := Filter.Eventually.of_forall fun ω i => ((t ω).2.2 i).property.1
    majorant := Filter.Eventually.of_forall fun ω => broad_nn _ _ _ _
    positive := low.mono (fun _ hw => (pow_pos he _).trans_le hw)
    nonzero := cost.mono (fun _ hw => hw.1)
    fin := fin
    logarithm := lower_log (pow_pos he _) low fin
    linear := ratios_linear ht
    powers := ratios_integrable ht (by positivity)
    first := ?_
    moment := ?_
    schmidt := cost.mono (fun _ hw => hw.2) }
  · filter_upwards [eq] with ω hw using occupation_rule hw Y
  · rw [Fintype.card_fin]
    exact h.2.2.2.1
  · rw [Fintype.card_fin]
    exact exterior_mean q (Fintype.card_fin (m+n)) (Mode (m+n))
      (by simp [Mode,Nat.mul_comm]) he.le hq h.2.2.2.2.2

theorem measured_tail (hb : 0 < b) (hu : b ≤ 1/2) (he : 0 < e) (he' : e ≤ 1)
    (h : Measured P e K Y s t)
    (hs : Integrable (fun ω => observed m n b (K ω) Y) P)
    (hg : Integrable (fun ω => vacuum m n b (t ω)) P) :
    (∫ ω, observed m n b (K ω) Y ∂P) ≤
      (∫ ω, vacuum m n b (t ω) ∂P) + 6 * ((m+n:ℕ):ℝ) * e^b := by
  simpa only [Fintype.card_fin] using tail_bound hb hu he he' hs hg (h.data hb hu he he')

end Monitoring.Clip
