import BondMultiChoice
import BondMultiActual

/-! All switch values use a common measurable operator. Only
joint evaluation of one scalar path and the deterministic
coefficient arrays is required. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical NNReal
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {ends : I → Occ k} {F : Channels I J k} {D : J → Channel k}
    {W : ℝ → Ω → ℝ} {h ν g T a μ : ℝ}

def Readable (F : Channels I J k) : Prop :=
  ∀ j y, entrywise (fun x : ℝ × ℝ × ℝ =>
    (F j x.1 x.2.1).action (x.2.1-x.1) y x.2.2)

def Joint (W : ℝ → Ω → ℝ) := Measurable (fun x : ℝ × Ω => W x.1 x.2)

omit [DecidableEq I] in
theorem splitStep_entries (hf : Readable F) (hw : Joint W)
    (n : ℕ) {u v : Sample k J Ω → ℝ} (hu : Measurable u) (hv : Measurable v) (y : I → ℂ) :
    entrywise (fun p => splitStep F (watch W) n (u p) (v p) y p) := by
  induction n generalizing u v with
  | zero =>
    simp only [splitStep,stepWord]
    induction order J with
    | nil => exact constant_entries _
    | cons i l ih =>
      have H : Measurable (fun p : Sample k J Ω => p.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have h1 : Measurable (fun p : Sample k J Ω => watch W i (u p) p) :=
        Measurable.comp hw (hu.prodMk H)
      have h2 : Measurable (fun p : Sample k J Ω => watch W i (v p) p) :=
        Measurable.comp hw (hv.prodMk H)
      exact ((hf i y).precompose (hu.prodMk (hv.prodMk (h2.sub h1)))).product ih
  | succ n ih =>
    have hm : Measurable (fun p => mid (u p) (v p)) := by unfold mid; fun_prop
    exact (ih hm hv).product (ih hu hm)

omit [DecidableEq I] in
theorem splitRun_entries (hf : Readable F) (hw : Joint W)
    (n : ℕ) (T : ℝ) (l : List (Tick k)) (q : ℕ) {u : Sample k J Ω → ℝ}
    (hu : Measurable u) (y : I → ℂ) :
    entrywise (fun p => splitRun F (watch W) label n T q (u p)
      (l.map (timed T p.1)) y p) := by
  induction l generalizing u q with
  | nil => exact splitStep_entries hf hw n hu measurable_const y
  | cons b l ih =>
    have hb : Measurable (fun p : Sample k J Ω => tickTime T p.1 b) :=
      (tick_measurable T b).comp measurable_fst
    have hl : Measurable (@label k J Ω q) := (measurable_pi_apply q).comp
      (measurable_snd.comp measurable_snd)
    have hj : entrywise (fun p : Sample k J Ω => jump b.1 (label q p)) :=
      (jump_complete b.1).1.precompose hl
    exact (ih (q+1) hb).product (hj.product (splitStep_entries hf hw n hu hb y))

omit [DecidableEq I] in
theorem recorded_entries (hf : Readable F) (hw : Joint W)
    (T : ℝ) (n : ℕ) (y : I → ℂ) : entrywise (recorded F W T n y) := by
  have hl : Selects (fun v : Sample k J Ω => orderedTicks T v.1) :=
    fun l => measurable_fst (orderedTicks_selects T k l)
  intro i j
  exact hl.meas (g:=fun l p => splitRun F (watch W) label n T 0 0
    (l.map (timed T p.1)) y p i j) (fun l =>
      splitRun_entries hf hw n T l 0 measurable_const y i j)

end Monitoring.Bond
