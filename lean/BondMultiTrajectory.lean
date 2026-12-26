import BondMultiTrack

/-! The exact switched dyadic product cut at arbitrary projection
times. Equality of consecutive times costs zero and consumes no
additional Gaussian sample. -/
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

def splitStep (F : Channels I J k) (W : J → ℝ → Ω → ℝ) :
    ℕ → ℝ → ℝ → (I → ℂ) → Ω → Mat k
  | 0,u,r => stepWord F W u r
  | n+1,u,r => fun y ω =>
    splitStep F W n (mid u r) r y ω * splitStep F W n u (mid u r) y ω

def splitRun (F : Channels I J k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (n : ℕ) (T : ℝ) : ℕ → ℝ → List (ℝ × Fin k) → (I → ℂ) → Ω → Mat k
  | _,u,[] => splitStep F W n u T
  | q,u,(r,i)::l => fun y ω => splitRun F W lamp n T (q+1) r l y ω *
      (jump i (lamp q ω) * splitStep F W n u r y ω)

def switched (F : Channels I J k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (T : ℝ) (l : List (ℝ × Fin k)) (n : ℕ) :=
  splitRun F W lamp n T 0 0 l

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem stepWord_zero (F : Channels I J k) (W : J → ℝ → Ω → ℝ)
    (u : ℝ) (y : I → ℂ) (ω : Ω) : stepWord F W u u y ω = 1 := by
  unfold stepWord
  induction order J with
  | nil => rfl
  | cons i l ih =>
    simp only [Refine.word,sub_self,Pulse.at_zero,Matrix.one_mul]
    simpa only [sub_self,Pulse.at_zero] using ih

omit [MeasurableSpace Ω] in
theorem Track.dyadic (hk : Track ends W lamp K h ν g q u H)
    (hf : Limits ends F h ν g) (hur : u ≤ r) (n : ℕ) :
    Track ends W lamp (fun y ω => splitStep F W n u r y ω * K y ω) h ν g q r H := by
  induction n generalizing u r K with
  | zero =>
    rw [splitStep]
    rcases hur.eq_or_lt with rfl|ht
    · simpa only [stepWord_zero,Matrix.one_mul] using hk
    exact hk.add hf ht
  | succ n ih =>
    have hu : u ≤ mid u r := by unfold mid; linarith
    have hr : mid u r ≤ r := by unfold mid; linarith
    simpa only [splitStep,Matrix.mul_assoc] using ih (ih hk hu) hr

omit [MeasurableSpace Ω] in
theorem Track.run (hk : Track ends W lamp K h ν g q u H)
    (hf : Limits ends F h ν g) (hu : u ≤ T) (n : ℕ)
    {l : List (ℝ × Fin k)} (hl : Ordered u T l) :
    Track ends W lamp (fun y ω => splitRun F W lamp n T q u l y ω * K y ω)
      h ν g (q+l.length) T (H ∪ (l.map Prod.snd).toFinset) := by
  induction l generalizing K u q H with
  | nil => simpa only [List.length_nil,List.map_nil,List.toFinset_nil,union_empty,
      Nat.add_zero,splitRun] using hk.dyadic hf hu n
  | cons a l ih =>
    obtain ⟨r,i⟩ := a
    obtain ⟨hur,hr,hL⟩ := hl.tail
    have hh := ih ((hk.dyadic hf hur n).read i) hr hL
    have hq : q+1+l.length = q+(l.length+1) := by omega
    rw [hq,union_assoc,show {i} ∪ (l.map Prod.snd).toFinset =
      insert i (l.map Prod.snd).toFinset by ext; simp] at hh
    simpa only [splitRun,Matrix.mul_assoc,List.length_cons,List.map_cons,List.toFinset_cons] using hh

theorem switched_paid (hf : Limits ends F h ν g) (ht : 0 ≤ T)
    {l : List (ℝ × Fin k)} (hl : Ordered 0 T l)
    (hw : WienerLaw ξ W lamp l.length T) (n : ℕ) :
    Paid ends ξ (switched F W lamp T l n) h ν g T (l.map Prod.snd).toFinset := by
  have hh := (Track.start ends W lamp h ν g).run hf ht n hl
  simp only [zero_add,empty_union,Matrix.mul_one] at hh
  exact hh.paid hw

end Monitoring.Bond
