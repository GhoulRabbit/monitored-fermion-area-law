import BondMultiTimes

/-! A countable partition argument for the random chronological
ordering. It also allows variable lengths and tied clock times. -/
noncomputable section
namespace Monitoring.Bond
open Finset MeasureTheory ProbabilityTheory Real
open scoped Classical NNReal
variable {k : ℕ} {T : ℝ}

variable {Ω A B : Type*} [MeasurableSpace Ω] {f : Ω → A}

def Selects (f : Ω → A) := ∀ a, MeasurableSet {ω | f ω = a}

theorem Selects.const (a : A) : Selects (fun _ : Ω => a) := by
  intro b
  by_cases h : a = b <;> simp [h]

theorem Selects.link [Countable A] (hf : Selects f) {g : A → Ω → B}
    (hg : ∀ a, Selects (g a)) : Selects (fun ω => g (f ω) ω) := by
  intro b
  have he : {ω | g (f ω) ω = b} = ⋃ a, {ω | f ω = a} ∩ {ω | g a ω = b} := by
    ext; simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hg a b)

theorem Selects.meas [Countable A] [MeasurableSpace B] (hf : Selects f) {g : A → Ω → B}
    (hg : ∀ a, Measurable (g a)) : Measurable (fun ω => g (f ω) ω) := by
  intro S hS
  have he : (fun ω => g (f ω) ω) ⁻¹' S = ⋃ a, {ω | f ω = a} ∩ (g a ⁻¹' S) := by
    ext; simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hg a hS)

theorem Selects.branch {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {g : Ω → A} (hf : Selects f) (hg : Selects g) :
    Selects (fun ω => if p ω then f ω else g ω) := by
  intro a
  have he : {ω | (if p ω then f ω else g ω) = a} =
      ({ω | p ω} ∩ {ω | f ω = a}) ∪ ({ω | p ω}ᶜ ∩ {ω | g ω = a}) := by
    ext ω
    by_cases h : p ω <;> simp [h]
  rw [he]
  exact (hp.inter (hf a)).union (hp.compl.inter (hg a))

theorem select_ticks (k : ℕ) : Selects (@ticks k) := by
  let q := fun z : Clock k => fun i => (z i).1
  have hm : Measurable q := measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)
  have hc : Selects q := fun a => hm (measurableSet_singleton a)
  let g := fun c : Fin k → ℕ => (univ : Finset (Fin k)).toList.flatMap fun i =>
    (List.range (c i)).map (Prod.mk i)
  exact hc.link (g:=fun c _ => g c) (fun _ => Selects.const _)

theorem select_insert (T : ℝ) (b : Tick k) (l : List (Tick k)) :
    Selects (fun z : Clock k =>
      l.orderedInsert (fun c d => tickTime T z c ≤ tickTime T z d) b) := by
  induction l with
  | nil => exact Selects.const [b]
  | cons i l ih =>
    simp only [List.orderedInsert]
    exact Selects.branch (measurableSet_le (tick_measurable T b) (tick_measurable T i))
      (Selects.const _) (ih.link (g:=fun s _ => i::s) fun _ => Selects.const _)

theorem select_sort (T : ℝ) (l : List (Tick k)) :
    Selects (fun z : Clock k =>
      l.insertionSort (fun c d => tickTime T z c ≤ tickTime T z d)) := by
  induction l with
  | nil => exact Selects.const []
  | cons i l ih =>
    exact ih.link (g:=fun r z => r.orderedInsert (fun c d => tickTime T z c ≤ tickTime T z d) i)
      (select_insert T i)

theorem orderedTicks_selects (T : ℝ) (k : ℕ) : Selects (@orderedTicks k T) :=
  (select_ticks k).link (g:=fun l z => l.insertionSort
    (fun c d => tickTime T z c ≤ tickTime T z d)) (select_sort T)

end Monitoring.Bond
