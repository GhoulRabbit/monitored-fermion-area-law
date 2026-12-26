import RefineEulerCell

/-! # Parsing the common records of an exact and an affine step. -/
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

def splitOne (p : Record J q (n+1)) : Record J q n × (J → ℝ) :=
  ((splitNoise n 1 p).1,fun j => (splitNoise n 1 p).2 (0,j))

theorem splitOne_law (J : Type) [Fintype J] (q n : ℕ) :
    MeasurePreserving (splitOne (J:=J) (q:=q) (n:=n)) (incrementLaw J q (n+1))
      ((incrementLaw J q n).prod (Measure.pi fun _ : J => white)) := by
  let E := Equiv.uniqueProd J (Fin 1)
  have he := measurePreserving_piCongrLeft (fun _ : J => white) E
  exact ((MeasurePreserving.id _).prod he).comp (splitNoise_law J q n 1)

omit [MeasurableSpace Ω] in
theorem Parses.affine {p : RecordPair k} (h : Parses W lamp t q n K L p)
    (D : J → Channel k) (ht : t n < t (n+1)) :
    Parses W lamp t q (n+1) (fun ω => Refine.slice D W (t n) (t (n+1)) ω * K ω)
      (fun ω => eulerSlice D W (t n) (t (n+1)) ω * L ω)
      (p.append (.affine D (t n) (t (n+1)))) := by
  obtain ⟨f,hf,hK,hL⟩ := h
  refine ⟨_,(hf.prod (MeasurePreserving.id _)).comp (splitOne_law J q n),?_,?_⟩
  · intro ω
    change (RecordPair.affine D (t n) (t (n+1))).fine
      (fun j => normalize (t (n+1)-t n) (W j (t (n+1)) ω-W j (t n) ω)) *
      p.fine (f (WienerRecord W lamp q n t ω)) = _
    rw [hK]
    congr 1
    apply word_point
    intro i _
    exact congrArg ((D i).pulse (t n) (t (n+1))) (step_normalize (sub_pos.mpr ht) _)
  · intro ω
    change (RecordPair.affine D (t n) (t (n+1))).coarse
      (fun j => normalize (t (n+1)-t n) (W j (t (n+1)) ω-W j (t n) ω)) *
      p.coarse (f (WienerRecord W lamp q n t ω)) = _
    rw [hL]
    congr 1
    apply word_point
    intro i _
    exact congrArg ((D i).euler (t n) (t (n+1))) (step_normalize (sub_pos.mpr ht) _)


end Monitoring.Refine
