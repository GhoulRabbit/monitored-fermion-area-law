import RowExterior
import RowAction

/-! A component is integrated in physical time, using the deterministic
input estimate for each independent layer. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Twist Frame Clip Sector MeasureTheory Frontier
open scoped Classical Kronecker
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] {k n : ℕ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {c : Key n k I} [MeasurableSpace Ω] {ξ η : ℕ → Measure Ω}

omit [MeasurableSpace Ω] in
theorem restricted_point {x y : Ω} {m : ℕ}
    (he : ∀ u, U m u x = U m u y) (c : Key n k I) (g : Tape k I n) :
    restricted ends A U c g m x = restricted ends A U c g m y := by
  unfold restricted slice
  refine congrArg (through _ _ _) (parity_point ?_ _ _ _)
  intro u
  simp only [rowPair, he]

theorem restricted_fresh {m : ℕ} (hi : independentLayers ξ η U n) (hm : m < n+1) :
    fresh ξ η (restricted ends A U c g) m := by
  obtain ⟨f,hf,hu,hp⟩ := hi m (by omega)
  exact ⟨f,hf,fun p => restricted_point (fun u => hu u p) c g,
    fun j hj p => restricted_point (fun u => hp j hj u p) c g⟩

theorem restricted_entries {m : ℕ} (he : ∀ y, entrywise (U m y)) :
    entrywise (restricted ends A U c g m) := by
  unfold restricted slice
  apply through_entries
  apply parity_entries
  intro y _ i j
  simp only [rowPair, pair, onFirst, kronecker_apply, transpose_apply, conjTranspose_apply]
  exact ((he _ _ _).mul measurable_const).mul (Complex.continuous_conj.measurable.comp
    ((he _ _ _).mul measurable_const))

def output (ends : I → Occ k) (A : ℕ → Finset I) (U : ℕ → (I → ℂ) → Ω → Mat k)
    (Y : Matrix (Occ k) J ℂ) (c : Key n k I) (ω : Ω) :=
  drop (applyTwin (grouped ends A U c ω) (density Y))

omit [DecidableEq I] [Fintype I] [MeasurableSpace Ω] in
theorem run_eq (B : ℕ → Ω → Kernel k) (X : Twin k Unit) (m : ℕ) (ω : Ω) :
    runLayers B X (m+1) ω = applyTwin (series B m ω) X := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [runLayers, series, applyTwin_mul] at ih ⊢; exact congrArg _ ih

variable [IsProbabilityMeasure (ξ 0)] [∀ m, SFinite (ξ m)] [∀ m, SFinite (η m)]

omit [DecidableEq I] [Fintype I] in
theorem run_price (X : Twin k Unit) (hX : schmidtSum X ≤ 1)
    (B : ℕ → Ω → Kernel k) (b : ℕ → ℝ) (N : ℕ)
    (hf : ∀ m < N, fresh ξ η B m)
    (hp : ∀ m < N, 0 ≤ b m ∧ entrywise (B m) ∧
      ∀ Z, recordPrice (η m) (fun ω => applyTwin (B m ω) Z) (b m * schmidtSum Z)) :
    recordPrice (ξ N) (runLayers B X N) (∏ m ∈ range N, b m) := by
  induction N with
  | zero =>
    rw [range_zero, prod_empty]
    exact ⟨constant_entries X, integrable_const (μ:=ξ 0) (schmidtSum X),
      by simpa [runLayers] using hX⟩
  | succ m ih =>
    have prior := ih (fun i hi => hf i (by omega)) (fun i hi => hp i (by omega))
    obtain ⟨f, hmf, hb, hg⟩ := hf m (by omega)
    obtain ⟨ha, hB, hp'⟩ := hp m (by omega)
    rw [prod_range_succ, mul_comm]
    exact refresh_price (B:=B m) hmf (run_meet X f m hg) hb prior ha hB hp'

variable [NeZero k] {x h ν a : ℝ}

theorem component_price (hR : 1 < reduced x)
    (hp : layerPrice ends A U n η x h ν a)
    (hg : g ∈ (tape A U n).live) (hc : c ∈ marks ends univ g)
    (he : ∀ m ≤ n, ∀ y, entrywise (U m y))
    (hi : independentLayers ξ η U n)
    {Y : Matrix (Occ k) J ℂ} (hY : probabilityWeight Y = 1) :
    recordPrice (ξ (n+1)) (output ends A U Y c)
      (∏ b ∈ (decode ends c).1, localCharge Tile.used Tile.odd x h ν a b) := by
  have h₀ := (norm_density Y).trans hY
  have h₁ := run_price (ξ:=ξ) (η:=η) _ h₀.le (restricted ends A U c g)
    (layerCharge ends x h ν a {c}) (n+1)
    (fun _ hm => restricted_fresh hi hm)
    (fun m hm => ⟨layer_nonneg hR m, restricted_entries (he _ (by omega)),
      hp g hg c hc m (by omega)⟩)
  unfold output
  simp only [grouped_eq hg hc]
  simpa only [run_eq, layer_product, prod_singleton] using drop_price h₁

end Monitoring.Bond.Row
