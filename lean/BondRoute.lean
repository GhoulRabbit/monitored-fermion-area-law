import BondColumns
import BondInstrument

/-! This interface asks for the transport estimate on the actual
ordered product of restricted matrices. Both the expansion and
the exterior identity have disappeared from its hypotheses. -/
noncomputable section
namespace Monitoring.Bond
open Finset Matrix Twist Frame Clip Sector Frontier MeasureTheory
open scoped Classical
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {k n : ℕ}
    [NeZero k] [MeasurableSpace Ω] {ξ : Measure Ω} {x h ν a : ℝ}
    {ends : I → Occ k} {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {l : List (Fin k)} {h2 : ∀ e, (ends e).card ≤ 2}

def linked (J : Type*) [Fintype J] [DecidableEq J] (A : ℕ → Finset I) (n : ℕ)
    (l : List (Fin k)) (ξ : Measure Ω) (x h ν a : ℝ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hf : ∀ j i, Flip (atSite i) (fun e => decide (i ∈ ends e)) (U j)) : Prop :=
  let D := columnData J A n l hf
  ∀ g ∈ (tape J A U n).live, ∀ t ⊆ marks ends l.toFinset g, t.Nonempty →
    ∀ X Y : Matrix (Occ k) J ℂ, probabilityWeight X = 1 → probabilityWeight Y = 1 →
      Schedule J (catalog J ends A U n l.toFinset).toList
        (fun c => (D.visit h2 c).odd (D.visit h2 c).narrow) ξ
        (fun ω => applyTwin (series (restricted J ends A U t g) n ω) (Twist.join X Y))
        (finalSites l.toFinset) t
        (∏ c ∈ t, ∏ i ∈ (decode ends c).1, localCharge Tile.used Tile.odd x h ν a i)

set_option maxHeartbeats 550000 in
theorem linked.routed {hf : ∀ j i, Flip (atSite i) (fun e => decide (i ∈ ends e)) (U j)}
    (hp : linked J A n l ξ x h ν a h2 hf) :
    Frontier.routed (components J ends A U n l) (columnData J A n l hf) ξ x h ν a h2 := by
  intro X Y hx hy t ht hn
  obtain ⟨g,hg,htg⟩ := family_iff.mp ht
  have he : (components J ends A U n l).exterior (Twist.join X Y) t =
      fun ω => applyTwin (series (restricted J ends A U t g) n ω) (Twist.join X Y) :=
    funext (exterior_product hg htg (Twist.join X Y))
  rw [he]
  exact hp g hg t htg hn X Y hx hy

end Monitoring.Bond
