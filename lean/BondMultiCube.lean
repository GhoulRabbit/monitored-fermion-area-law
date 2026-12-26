import BondMultiReady

/-! For a fixed ordering every channel gets its own independent
normal coordinate. The channel charges add without a factor for
the number of spectators. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix MeasureTheory ProbabilityTheory Refine Frame Sector Clip
open scoped Classical
variable {k : ℕ} {I : Type*} [DecidableEq I] {J : Type} [Fintype J]
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {ξ : Measure Ω} {η : Measure Λ} {ends : I → Occ k}
    {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
    {d v d' v' : I → ℝ} {p p' : Fin k → ℝ} {H H' : Occ k}

variable {F : J → (I → ℂ) → ℝ → Mat k} {b c : J → I → ℝ} {s : J → Fin k → ℝ}

def cube (F : J → (I → ℂ) → ℝ → Mat k) :
    (l : List J) → (I → ℂ) → (Fin l.length → ℝ) → Mat k
  | [],_,_ => 1
  | i::l,y,w => F i y (w ⟨0,by simp⟩) * cube F l y (fun z => w z.succ)

omit [Fintype J] [DecidableEq I] in
theorem cube_word (F : J → (I → ℂ) → ℝ → Mat k) (l : List J)
    (y : I → ℂ) (w : J → ℝ) :
    cube F l y (fun z => w (l.get z)) = word (coordinate (fun j => F j y)) l w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [cube,Refine.word]
    exact congrArg (F i y (w i) * ·) ih

theorem split_head (n : ℕ) :
    MeasurePreserving (fun w : Fin (n+1) → ℝ => ((fun j : Fin n => w j.succ),w 0))
      (Measure.pi fun _ : Fin (n+1) => white)
      ((Measure.pi fun _ : Fin n => white).prod white) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => white) 0
  have ht := Measure.measurePreserving_swap.comp h
  exact ht

omit [Fintype J] in
theorem ready_cube (hf : ∀ j, Ready ends white (F j) (b j) (c j) (s j) ∅) (l : List J) :
    Ready ends (Measure.pi fun _ : Fin l.length => white) (cube F l)
      (l.map b).sum (l.map c).sum (l.map s).sum ∅ := by
  induction l with
  | nil => exact Ready.idle _ _
  | cons i l ih =>
    simpa only [empty_union,List.map_cons,List.sum_cons] using
      (ih.fresh (hf i)).pull (split_head l.length)

theorem order_law (J : Type) [Fintype J] :
    MeasurePreserving (fun w : J → ℝ => fun z => w ((order J).get z))
      (Measure.pi fun _ : J => white) (Measure.pi fun _ : Fin (order J).length => white) := by
  have hb : Function.Bijective (order J).get := by
    refine ⟨fun _ _ h => (order_nodup J).get_inj_iff.mp h,?_⟩
    intro j
    exact List.mem_iff_get.mp (by simp [order])
  let e := Equiv.ofBijective (order J).get hb
  exact (measurePreserving_piCongrLeft (fun _ => white) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)

theorem ready_order (hf : ∀ j, Ready ends white (F j) (b j) (c j) (s j) ∅) :
    Ready ends (Measure.pi fun _ : J => white)
      (fun y => word (coordinate (fun j => F j y)) (order J))
      (∑ j, b j) (∑ j, c j) (∑ j, s j) ∅ := by
  have h := (ready_cube hf (order J)).pull (order_law J)
  simp only [cube_word,order,sum_map_toList] at h
  exact h

end Monitoring.Bond
