import RefineEnergy

/-! # Energy increments equal centered squared errors -/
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

theorem shifted_square (x y z w : ℂ) (p q r : ℝ) (ha : p=q+r)
    (hb : p • x = q • y + r • z) :
    p * ‖x‖^2 - p * ‖x-w‖^2 =
      (q * ‖y‖^2 - q * ‖y-w‖^2) + (r * ‖z‖^2 - r * ‖z-w‖^2) := by
  have he := congrArg Complex.re hb
  have hi := congrArg Complex.im hb
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at he hi
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linarith only [congrArg (fun a => a * w.re) he,congrArg (fun a => a * w.im) hi,
    congrArg (fun a => a * w.re ^ 2) ha,congrArg (fun a => a * w.im ^ 2) ha]

omit [Fintype J] in
theorem Averaged.entry (hd : Averaged D) (z : Coord J k) (h : u ≤ v) :
    (v-u) • value D z u v =
      (mid u v-u) • value D z u (mid u v) + (v-mid u v) • value D z (mid u v) v := by
  exact congrArg (fun A : Mat k => A z.2.2 z.2.1) (hd z.1 u v h)

theorem Averaged.shift (hd : Averaged D) (a b : ℝ) (h : u ≤ v) :
    energy D u v - spread D a b u v =
      (energy D u (mid u v) - spread D a b u (mid u v)) +
      (energy D (mid u v) v - spread D a b (mid u v) v) := by
  simp only [energy,spread,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [← mul_sub (factor D z),← mul_add (factor D z)]
  apply congrArg (factor D z * ·)
  exact shifted_square _ _ _ _ _ _ _ (by ring) (hd.entry z h)

theorem Averaged.levels_shift (hd : Averaged D) (a b : ℝ) (h : u ≤ v) (j : ℕ) :
    levels (energy D) j u v - levels (spread D a b) j u v = energy D u v - spread D a b u v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    obtain ⟨hl,hr⟩ := mid_bounds h
    rw [levels,levels,hd.shift a b h]
    linarith only [ih hl,ih hr]

theorem Averaged.pythagoras (hd : Averaged D) (h : u ≤ v) (j : ℕ) :
    levels (spread D u v) j u v = levels (energy D) j u v - energy D u v := by
  have he := hd.levels_shift u v h j
  have hz : spread D u v u v = 0 := by simp [spread]
  linarith only [he,hz]

theorem levels_le {f : ℝ → ℝ → ℝ} {c : ℝ} (hf : ∀ u v, u ≤ v → f u v ≤ c * (v-u))
    (j : ℕ) (h : u ≤ v) : levels f j u v ≤ c * (v-u) := by
  induction j generalizing u v with
  | zero => exact hf u v h
  | succ j ih =>
    obtain ⟨hl,hr⟩ := mid_bounds h
    rw [levels]
    linarith only [ih hl,ih hr]

theorem levels_nonnegative {f : ℝ → ℝ → ℝ} (hf : ∀ u v, u ≤ v → 0 ≤ f u v)
    (j : ℕ) (h : u ≤ v) : 0 ≤ levels f j u v := by
  induction j generalizing u v with
  | zero => exact hf u v h
  | succ j ih =>
    obtain ⟨hl,hr⟩ := mid_bounds h
    rw [levels]
    exact add_nonneg (ih hl) (ih hr)

end Monitoring.Refine
