import BondMultiPaid
import BondMultiBrownian

/-! A partial path uses exactly the increments and lamps it has
seen. Its time partition is existential, so a new interval or
instantaneous projection can be appended directly. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {ends : I → Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {d v d' v' : I → ℝ} {p p' : Fin k → ℝ} {H H' : Occ k}
variable {F : Channels I J k} {h ν g u r T : ℝ} {q n : ℕ}
    {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}

def Track (ends : I → Occ k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (K : (I → ℂ) → Ω → Mat k) (h ν g : ℝ) (q : ℕ) (u : ℝ) (H : Occ k) : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ) (A : (I → ℂ) → Record J q n → Mat k),
    t 0 = 0 ∧ t n = u ∧ (∀ i < n, t i < t (i+1)) ∧ Paid ends (incrementLaw J q n) A h ν g u H ∧
      ∀ y ω, A y (WienerRecord W lamp q n t ω) = K y ω

omit [MeasurableSpace Ω] in
theorem Track.start (ends : I → Occ k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (h ν g : ℝ) : Track ends W lamp (fun _ _ => 1) h ν g 0 0 ∅ := by
  refine ⟨0,fun _ => 0,fun _ _ => 1,rfl,rfl,by simp,?_,fun _ _ => rfl⟩
  exact (Paid.idle (ξ:=Measure.dirac ()) ends h ν g).pull (initial_law J)

omit [MeasurableSpace Ω] in
theorem Track.read (hk : Track ends W lamp K h ν g q u H) (i : Fin k) :
    Track ends W lamp (fun y ω => jump i (lamp q ω) * K y ω) h ν g (q+1) u (H ∪ {i}) := by
  obtain ⟨n,t,A,h0,hu,ht,hp,he⟩ := hk
  have ha := (hp.fresh (Paid.project i ends h ν g)).pull (splitLamp_law J q n)
  rw [add_zero] at ha
  refine ⟨n,t,_,h0,hu,ht,ha,?_⟩
  intro y ω
  exact congrArg (jump i (lamp q ω) * ·) (he y ω)

def breakNoise (J : Type) (q n : ℕ) (p : Record J q (n+1)) : Record J q n × (J → ℝ) :=
  ((splitNoise n 1 p).1,fun j => p.1 (Fin.last n,j))

theorem breakNoise_law (J : Type) [Fintype J] (q n : ℕ) :
    MeasurePreserving (breakNoise J q n) (incrementLaw J q (n+1))
      ((incrementLaw J q n).prod (Measure.pi fun _ : J => white)) := by
  let e : J ≃ (Fin 1 × J) :=
    ⟨fun j => (0,j),Prod.snd,fun _ => rfl,fun p => Prod.ext (Subsingleton.elim _ _) rfl⟩
  have he := (measurePreserving_piCongrLeft (fun _ => white) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
  exact ((MeasurePreserving.id _).prod he).comp (splitNoise_law J q n 1)

def stepWord (F : Channels I J k) (W : J → ℝ → Ω → ℝ) (u r : ℝ) (y : I → ℂ) :=
  Refine.word (fun j ω => (F j u r).action (r-u) y (W j r ω - W j u ω)) (order J)

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem read_step (F : Channels I J k) (W : J → ℝ → Ω → ℝ) (ht : u < r) (y : I → ℂ) (ω : Ω) :
    unitStep F u r y (fun j => Refine.normalize (r-u) (W j r ω - W j u ω)) =
      stepWord F W u r y ω := by
  apply word_point
  intro j _
  simp [coordinate,step_normalize (sub_pos.mpr ht)]

omit [MeasurableSpace Ω] in
theorem Track.add (hk : Track ends W lamp K h ν g q u H)
    (hf : Limits ends F h ν g) (hur : u < r) :
    Track ends W lamp (fun y ω => stepWord F W u r y ω * K y ω) h ν g q r H := by
  obtain ⟨n,t,A,h0,hu,ht,hp,he⟩ := hk
  let s := fun j : ℕ => if j ≤ n then t j else r
  have hs : ∀ i ≤ n, s i = t i := fun i hi => if_pos hi
  have hs0 : s 0 = 0 := (hs 0 (Nat.zero_le _)).trans h0
  have hsn : s n = u := (hs n le_rfl).trans hu
  have hsr : s (n+1) = r := if_neg (by omega)
  have hst : ∀ i < n+1, s i < s (i+1) := by
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · rw [hsn,hsr]
      exact hur
    rw [hs i h.le,hs (i+1) h]
    exact ht _ h
  have ha := (hp.fresh (hf.step hur)).pull (breakNoise_law J q n)
  rw [show u + (r-u) = r by ring,union_empty] at ha
  refine ⟨n+1,s,_,hs0,hsr,hst,ha,?_⟩
  intro y ω
  have hfirst : (breakNoise J q n (WienerRecord W lamp q (n+1) s ω)).1 =
      WienerRecord W lamp q n t ω := by
    refine Prod.ext ?_ ?_
    rotate_left
    · rfl
    funext a
    simp only [breakNoise,splitNoise,WienerRecord,Fin.coe_castAdd,intervalLength,
      hs _ a.1.isLt,hs _ a.1.isLt.le]
  have hlast : (breakNoise J q n (WienerRecord W lamp q (n+1) s ω)).2 =
      (fun j => Refine.normalize (r-u) (W j r ω - W j u ω)) := by
    funext j
    simp only [breakNoise,WienerRecord,Fin.val_last,intervalLength,hsr,hsn]
  dsimp only
  rw [hfirst,hlast,he,read_step F W hur]

theorem Track.paid (hk : Track ends W lamp K h ν g q u H)
    (hw : WienerLaw ξ W lamp q u) : Paid ends ξ K h ν g u H := by
  obtain ⟨n,t,A,h0,hu,ht,hp,he⟩ := hk
  rw [← funext fun y => funext (he y)]
  exact hp.pull (hw n t h0.ge hu.le ht)

end Monitoring.Bond
