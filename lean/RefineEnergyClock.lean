import RefineBalance

/-! # Summing the deterministic comparison over all random gaps -/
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

theorem levels_young (D : J → Channel k) (a b : ℝ) (h : u ≤ v) (x : ℝ) (j : ℕ) :
    2*x*levels (localCost D a b) j u v ≤
      x^2 * scale D * (v-u) + levels (spread D a b) j u v := by
  induction j generalizing u v with
  | zero => exact localCost_young D a b h x
  | succ j ih =>
    obtain ⟨hl,hr⟩ := mid_bounds h
    rw [levels,levels]
    linarith only [ih hl,ih hr]

theorem Averaged.gap_young (hd : Averaged D) (h : u ≤ v) (x : ℝ) (j l : ℕ) :
    2*x*gapCost D j l u v ≤ x^2 * scale D * (v-u) +
      (levels (energy D) (j+l) u v - levels (energy D) l u v) := by
  induction l generalizing u v with
  | zero =>
    have he := levels_young D u v h x j
    rw [hd.pythagoras h j] at he
    exact he
  | succ l ih =>
    obtain ⟨hl,hr⟩ := mid_bounds h
    have h1 := ih hl
    have h2 := ih hr
    rw [show j+l.succ = (j+l).succ from rfl]
    simp only [gapCost,levels] at h1 h2 ⊢
    linarith only [h1,h2]

def energyAt (D : J → Channel k) (T : ℝ) (rs : List (ℝ × Fin k)) (l : ℕ) :=
  onGaps (levels (energy D) l) T 0 rs

theorem Averaged.history_young (hd : Averaged D) (h : u ≤ T) (hs : Ordered u T rs)
    (x : ℝ) (j l : ℕ) :
    2*x*onGaps (gapCost D j l) T u rs ≤ x^2 * scale D * (T-u) +
      (onGaps (levels (energy D) (j+l)) T u rs - onGaps (levels (energy D) l) T u rs) := by
  induction rs generalizing u with
  | nil => exact hd.gap_young h x j l
  | cons p rs ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨hv,ht,hs'⟩ := hs.tail
    simp only [onGaps]
    linarith only [hd.gap_young hv x j l,ih ht hs']

theorem history_upper (D : J → Channel k) (h : u ≤ T) (hs : Ordered u T rs) (l : ℕ) :
    onGaps (levels (energy D) l) T u rs ≤ cap D * (T-u) := by
  have ha : ∀ a b, a ≤ b → levels (energy D) l a b ≤ cap D * (b-a) :=
    fun _ _ hab => levels_le (fun _ _ => energy_bound D) l hab
  induction rs generalizing u with
  | nil => exact ha u T h
  | cons p rs ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨hv,ht,hs'⟩ := hs.tail
    rw [onGaps]
    linarith only [ha u v hv,ih ht hs']

theorem energy_bounded (D : J → Channel k) (ht : 0 ≤ T) (hs : Ordered 0 T rs) :
    BddAbove (Set.range (energyAt D T rs)) := by
  refine ⟨cap D * (T-0),?_⟩
  rintro y ⟨l,rfl⟩
  exact history_upper D ht hs l

theorem Averaged.monotone (hd : Averaged D) (ht : 0 ≤ T) (hs : Ordered 0 T rs) :
    Monotone (energyAt D T rs) := by
  intro m n hmn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hmn
  rw [hj,add_comm]
  have he := hd.history_young ht hs 0 j m
  unfold energyAt
  linarith only [he]

theorem young_sqrt {y z c : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, 2*x*y ≤ x^2 * c + z) : y ≤ Real.sqrt (c*z) := by
  apply Real.le_sqrt_of_sq_le
  have he := mul_le_mul_of_nonneg_right (h (y/c)) hc.le
  rw [add_mul,show 2*(y/c)*y*c = 2*y^2 by field_simp; ring,
    show (y/c)^2*c*c = y^2 by field_simp; ring] at he
  linarith only [he]

def tailCost (D : J → Channel k) (T : ℝ) (rs : List (ℝ × Fin k)) (l : ℕ) :=
  Real.sqrt ((scale D*T+1) * ((⨆ n, energyAt D T rs n) - energyAt D T rs l))

theorem Averaged.history_bound (hd : Averaged D) (ht : 0 ≤ T) (hs : Ordered 0 T rs)
    (j l : ℕ) : onGaps (gapCost D j l) T 0 rs ≤ tailCost D T rs l := by
  have hc : 0 ≤ scale D * T := mul_nonneg (scale_nonnegative D) ht
  apply young_sqrt (by linarith)
  intro x
  have he := hd.history_young ht hs x j l
  have hu := le_ciSup (energy_bounded D ht hs) (j+l)
  unfold energyAt at hu ⊢
  linarith only [he,hu,sq_nonneg x]

theorem Averaged.tail_limit (hd : Averaged D) (ht : 0 ≤ T) (hs : Ordered 0 T rs) :
    Tendsto (tailCost D T rs) atTop (𝓝 0) := by
  have h := tendsto_atTop_ciSup (hd.monotone ht hs) (energy_bounded D ht hs)
  unfold tailCost
  simpa only [sub_self,mul_zero,Real.sqrt_zero] using
    ((h.const_sub (⨆ n, energyAt D T rs n)).const_mul (scale D*T+1)).sqrt

end Monitoring.Refine
