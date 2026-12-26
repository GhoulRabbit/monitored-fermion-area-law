import TwistTangent
import FlipLaw
noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real
variable {k : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J] [Fintype J]
    {ξ : Measure Ω} {K : Ω → Mat k} {s : Ω → ℝ} {t : Ω → Data k}
    {X : Matrix (Occ k) J ℂ} {l : List (Fin k)} {θ r C : ℝ}

def realCost (ξ : Measure Ω) (K : Ω → Mat k) (J : Type*) [DecidableEq J] [Fintype J]
    (l : List (Fin k)) (θ C : ℝ) :=
  ∀ X Y : Matrix (Occ k) J ℂ, probabilityWeight X = 1 → probabilityWeight Y = 1 →
    let f := fun ω => schmidtSum (boost θ l (join (K ω * X) (K ω * Y)))
    Integrable f ξ ∧ (∫ ω, f ω ∂ξ) ≤ C

theorem realCost.fixed (h : realCost ξ K J l θ C) (hx : probabilityWeight X = 1) :
    fixedBound ξ K X l θ C := by
  intro I
  exact h X (word I * X) hx ((multiply_weight (word_unit I) X).trans hx)

theorem occupations (hk : Sector.complete ξ K) (ht : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hx : probabilityWeight X = 1) (hl : l.Nodup) (hu : l.toFinset = univ)
    (hp : realCost ξ K J l θ (exp (2*k*r^3)))
    (hn : realCost ξ K J l (-θ) (exp (2*k*r^3)))
    (hr : 0 < r) (hr1 : r ≤ 1) (he : exp (-(2*θ)) = r^3) :
    let P := bornMeasure ξ (fun ω => K ω * X)
    (∫ ω, gen (t ω).1 (K ω * X) r⁻¹ ∂P) ≤ exp (6*k*r) ∧
    (∫ ω, excitations (t ω).1 (K ω * X) ∂P) ≤ 9*k*r := by
  letI := hk.probability hx
  have h := occupation_exp hk.1 ht eq hl hu (hp.fixed hx) (hn.fixed hx) hr hr1 he
  have hm := hk.1.product (constant_entries X)
  exact ⟨h.2, occupation_mean hm ht (weight_positive hm) hr hr1 h.1 h.2⟩

end Monitoring.Twist
