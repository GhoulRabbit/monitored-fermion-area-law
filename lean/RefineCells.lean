import RefineCertificate

/-!
# Nonuniform paired grids

The common partition, the maps refreshing a record, and the number
of cells may depend on both resolutions. Exact projective observations
are cells of width zero. The budget r can absorb integrated errors in
deterministic coefficients.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

variable {δ c t r : ℝ}

inductive Cells (δ c : ℝ) :
    Measure Ω → (Ω → Mat k) → (Ω → Mat k) → ℝ → ℝ → Prop where
  | start {ξ : Measure Ω} {K : Ω → Mat k} (hk : Sector.complete ξ K) : Cells δ c ξ K K 0 0
  | step {ξ η μ : Measure Ω} [SFinite ξ] [SFinite η]
      {K L X Y : Ω → Mat k} {t r w d : ℝ} {f : Ω × Ω → Ω}
      (h : Cells δ c ξ K L t r) (hw : 0 ≤ w) (hw' : w ≤ δ)
      (a : Paired η X Y (c*w^2+d))
      (hf : MeasurePreserving f (ξ.prod η) μ)
      (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
      (hX : ∀ p, X (f p) = X p.2) (hY : ∀ p, Y (f p) = Y p.2) :
      Cells δ c μ (fun ω => X ω * K ω) (fun ω => Y ω * L ω) (t+w) (r+d)
  | mono {ξ : Measure Ω} {K L : Ω → Mat k} {t r T R : ℝ}
      (h : Cells δ c ξ K L t r) (ht : t ≤ T) (hr : r ≤ R) : Cells δ c ξ K L T R

theorem Cells.jump [SFinite ξ] [SFinite η] {f : Ω × Ω → Ω}
    (h : Cells δ c ξ K L t r) (hδ : 0 ≤ δ) (a : Sector.complete η X)
    (hf : MeasurePreserving f (ξ.prod η) μ)
    (hK : ∀ p, K (f p) = K p.1) (hL : ∀ p, L (f p) = L p.1)
    (hX : ∀ p, X (f p) = X p.2) :
    Cells δ c μ (fun ω => X ω * K ω) (fun ω => X ω * L ω) t r := by
  simpa only [add_zero] using h.step le_rfl hδ (d:=0) (X:=X) (Y:=X)
    (by simpa using paired_self a) hf hK hL hX hX

theorem Cells.paired (h : Cells δ c ξ K L t r) (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    Paired ξ K L (dim k ^ 2 * (c*δ*t+r)) := by
  induction h with
  | start hk => simpa using paired_self hk
  | @step _ _ _ _ _ _ _ _ _ t r w d _ _ hw hw' a hf hK hL hX hY ih =>
    apply (ih.refresh a hf hK hL hX hY).mono
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hw) hc
    linarith only [hh]
  | mono _ ht hr ih =>
    apply ih.mono
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ht (mul_nonneg hc hδ)) hr) (sq_nonneg _)

variable {Z : ℕ → Ω → Mat k} {mesh rem : ℕ → ℝ}

/-- Summed local defects directly give the endpoint estimate in the common
record space. The bound is uniform over all finer resolutions. -/
theorem Cells.error (h : Cells δ c ξ K L t r) (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    ∃ x : MatrixError k ξ, (∀ᵐ ω ∂ξ, ∀ i j, K ω i j - L ω i j = x ω (i,j)) ∧
      ‖x‖ ^ 2 ≤ 2 * dim k * (dim k ^ 2 * (c*δ*t+r)) :=
  (h.paired hc hδ).error

def refinement_of_cells (hc : 0 ≤ c) (hδ : ∀ n, 0 ≤ mesh n)
    (hs : Tendsto mesh atTop (𝓝 0)) (hr : Tendsto rem atTop (𝓝 0))
    (h : ∀ n m, n ≤ m → Cells (mesh n) c ξ (Z m) (Z n) t (rem n)) : Refinement ξ Z :=
  refinement_of_cross (E:=fun n => dim k ^ 2 * (c*mesh n*t+rem n))
    (by simpa using ((((hs.const_mul c).mul_const t).add hr).const_mul (dim k ^ 2)))
    (fun n m hnm => (h n m hnm).paired hc (hδ n))

theorem limit_of_cells (hc : 0 ≤ c) (hδ : ∀ n, 0 ≤ mesh n)
    (hs : Tendsto mesh atTop (𝓝 0)) (hr : Tendsto rem atTop (𝓝 0))
    (h : ∀ n m, n ≤ m → Cells (mesh n) c ξ (Z m) (Z n) t (rem n)) :
    ∃ K : Ω → Mat k, Sector.complete ξ K ∧ strong ξ Z K :=
  (refinement_of_cells hc hδ hs hr h).limit fun n => ((h n n le_rfl).paired hc (hδ n)).left

end Monitoring.Refine
