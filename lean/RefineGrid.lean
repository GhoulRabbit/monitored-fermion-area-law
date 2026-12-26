import RefineNested
import RefineSchedule
import RefineSplit

/-!
# Joint evaluation of two nested grids at fixed clock times

The counter q counts rings, n counts fine intervals. A ring consumes a
single counting outcome and no time. Consecutive or endpoint rings and
unequal interval lengths are allowed. Both products use the same Wiener
coordinates, evaluated at actual times.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}

inductive Grid (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (t : ℕ → ℝ) (δ : ℝ) :
    ℕ → ℕ → (Ω → Mat k) → (Ω → Mat k) → ℝ → Prop where
  | start : Grid D W lamp t δ 0 0 (fun _ => 1) (fun _ => 1) 0
  | read {q n : ℕ} {K L : Ω → Mat k} {r : ℝ}
      (h : Grid D W lamp t δ q n K L r) (i : Fin k) :
      Grid D W lamp t δ (q+1) n (fun ω => Bond.jump i (lamp q ω) * K ω)
        (fun ω => Bond.jump i (lamp q ω) * L ω) r
  | cell {q n : ℕ} {K L : Ω → Mat k} {r : ℝ}
      (h : Grid D W lamp t δ q n K L r) (m : ℕ) (hu : t (n+m) - t n ≤ δ) :
      Grid D W lamp t δ q (n+m) (fun ω => subdivide D W t n m ω * K ω)
        (fun ω => Refine.slice D W (t n) (t (n+m)) ω * L ω) (r+budget D t n m)

def Parses (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool) (t : ℕ → ℝ) (q n : ℕ)
    (K L : Ω → Mat k) (p : RecordPair k) : Prop :=
  ∃ f : Record J q n → p.Space, MeasurePreserving f (incrementLaw J q n) p.law ∧
    (∀ ω, p.fine (f (WienerRecord W lamp q n t ω)) = K ω) ∧
    ∀ ω, p.coarse (f (WienerRecord W lamp q n t ω)) = L ω

variable {D : J → Channel k} {p : RecordPair k}

omit [MeasurableSpace Ω] in
theorem Parses.read (h : Parses W lamp t q n K L p) (i : Fin k) :
    Parses W lamp t (q+1) n (fun ω => Bond.jump i (lamp q ω) * K ω)
      (fun ω => Bond.jump i (lamp q ω) * L ω) (p.append (.ringAt i)) := by
  obtain ⟨f,hf,hK,hL⟩ := h
  refine ⟨_,(hf.prod (MeasurePreserving.id _)).comp (splitLamp_law J q n),?_,?_⟩
  · intro ω
    change Bond.jump i (lamp q ω) * p.fine (f (WienerRecord W lamp q n t ω)) = _
    rw [hK]
  · intro ω
    change Bond.jump i (lamp q ω) * p.coarse (f (WienerRecord W lamp q n t ω)) = _
    rw [hL]

omit [MeasurableSpace Ω] in
theorem Parses.cell (h : Parses W lamp t q n K L p) (D : J → Channel k)
    (ht : ∀ i < n+m, t i < t (i+1)) :
    Parses W lamp t q (n+m) (fun ω => subdivide D W t n m ω * K ω)
      (fun ω => Refine.slice D W (t n) (t (n+m)) ω * L ω)
      (p.append (.interval (intervalAtoms D t n m ht) (fineOrder J m) (coarseOrder J m))) := by
  obtain ⟨f,hf,hK,hL⟩ := h
  refine ⟨_,(hf.prod (MeasurePreserving.id _)).comp (splitNoise_law J q n m),?_,?_⟩
  · intro ω
    change fineWord (intervalAtoms D t n m ht) (fineOrder J m) (increments W t n m ω) *
      p.fine (f (WienerRecord W lamp q n t ω)) = _
    rw [fine_exact,hK]
  · intro ω
    change coarseWord (intervalAtoms D t n m ht) (coarseOrder J m) (increments W t n m ω) *
      p.coarse (f (WienerRecord W lamp q n t ω)) = _
    rw [coarse_exact,hL]

theorem interval_nonneg (ht : ∀ i < n+m, t i < t (i+1)) : 0 ≤ t (n+m) - t n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha := ih (fun i hi => ht i (by omega))
    have hb := ht (n+m) (by omega)
    rw [← Nat.add_assoc]
    linarith

omit [MeasurableSpace Ω] in
theorem Grid.parse (h : Grid D W lamp t δ q n K L r) (ht : ∀ i < n, t i < t (i+1)) :
    ∃ p : RecordPair k, Schedule δ (speed D) p (t n - t 0) r ∧ Parses W lamp t q n K L p := by
  induction h with
  | start =>
    rw [sub_self]
    exact ⟨_,Schedule.start,_,initial_law J,fun _ => rfl,fun _ => rfl⟩
  | read _ i ih =>
    obtain ⟨p,hp,he⟩ := ih ht
    exact ⟨_,hp.ring i,he.read i⟩
  | @cell q n K L r _ m hu ih =>
    obtain ⟨p,hp,he⟩ := ih (fun i hi => ht i (by omega))
    rw [show t (n+m) - t 0 = (t n - t 0) + (t (n+m) - t n) by ring,budget_eq D ht]
    exact ⟨_,Schedule.step _ hp (interval_nonneg ht) hu (fine_nodup J m) (order_perm J m)
      (mass_eq D ht).le,he.cell D ht⟩

theorem Grid.realizes (h : Grid D W lamp t δ q n K L r)
    (hw : WienerLaw ξ W lamp q T) (h₀ : 0 ≤ t 0) (hT : t n ≤ T)
    (ht : ∀ i < n, t i < t (i+1)) (hδ : 0 ≤ δ) :
    Realizes ξ K L δ (speed D) T r := by
  obtain ⟨p,hp,f,hf,hK,hL⟩ := h.parse ht
  have hg := hf.comp (hw n t h₀ hT ht)
  have hs := hp.mono (show t n - t 0 ≤ T by linarith) le_rfl
  have ha := Paired.pull (hs.estimate hδ) hg
  have hx : entrywise K := by rw [← funext hK]; exact ha.left.1
  have hy : entrywise L := by rw [← funext hL]; exact ha.right.1
  exact ⟨hx,hy,p,hs,_,hg,Eventually.of_forall hK,Eventually.of_forall hL⟩

end Monitoring.Refine
