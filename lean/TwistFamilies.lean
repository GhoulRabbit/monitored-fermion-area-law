import TwistHistory
import TwistRooted

/-! The two signs of the real boost have a common expansion and a common
tree budget. The local input is a bound for each joint family, including
the empty one. The output is the pair of Born estimates. -/
noncomputable section
namespace Monitoring.Twist
open Matrix Finset Frame Clip Sector MeasureTheory Real

structure Expansion {k : ℕ} {Ω : Type*} (C H J : Type*) [DecidableEq C] [DecidableEq J] [Fintype J]
    (K : Ω → Mat k) (l : List (Fin k)) where
  R : C → Occ k
  L : List C
  S : Finset H
  p : H → Finset C
  s : H → Occ k
  hL : L.Nodup
  hd : ∀ h ∈ S, ((activeList L (p h)).toFinset : Set C).PairwiseDisjoint R
  hu : ∀ h ∈ S, (activeList L (p h)).toFinset.biUnion R = l.toFinset ∩ s h
  U : H → Ω → DoubleOp (Occ k × J)
  he : ∀ ω, pairOp J (K ω) = ∑ h ∈ S, sector J (s h) * U h ω

namespace Expansion
variable {k M : ℕ} {Ω C H J B F : Type*} [MeasurableSpace Ω] [DecidableEq C]
    [DecidableEq J] [Fintype J] [Fintype F] {ξ : Measure Ω} {K : Ω → Mat k}
    {l : List (Fin k)} {θ u a b : ℝ}
    (E : Expansion C H J K l) (D : Columns k M B F E.L.toFinset)

def prices (ξ : Measure Ω) (θ a b : ℝ) : Prop :=
  ∀ X Y : Matrix (Occ k) J ℂ, probabilityWeight X = 1 → probabilityWeight Y = 1 →
    ∀ t ∈ supported E.L E.S E.p,
      recordPrice ξ (groupedVector E.R E.L E.S E.p E.s θ E.U (join X Y) t)
        (∏ c ∈ t, D.price θ a b c)

variable [Inhabited F]

theorem cost (hl : l.Nodup) (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (ht : |θ| = M*u/4) (h : E.prices D ξ θ a b) :
    realCost ξ K J l θ (exp (2*k*exp (-(M:ℝ)*u/6)^3)) := by
  intro X Y hx hy
  exact D.integral hu ha hb ht (physicalMarks hl E.R E.L E.S E.p E.s E.hL E.hd E.hu
    E.U E.he X Y (D.price θ a b) (h X Y hx hy))

theorem bounds {s : Ω → ℝ} {t : Ω → Data k} {X : Matrix (Occ k) J ℂ}
    (hk : Sector.complete ξ K) (hm : Measurable t)
    (eq : ∀ᵐ ω ∂ξ, K ω = (s ω:ℂ) • normal chainMajorana (t ω))
    (hx : probabilityWeight X = 1) (hl : l.Nodup) (hall : l.toFinset = univ)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : u ≤ b)
    (prices : ∀ θ : ℝ, |θ| = M*u/4 → E.prices D ξ θ a b) :
    let r := exp (-(M:ℝ)*u/6)
    let P := bornMeasure ξ (fun ω => K ω * X)
    (∫ ω, gen (t ω).1 (K ω * X) r⁻¹ ∂P) ≤ exp (6*k*r) ∧
    (∫ ω, excitations (t ω).1 (K ω * X) ∂P) ≤ 9*k*r := by
  have hpos : |(M:ℝ)*u/4| = M*u/4 := abs_of_nonneg (by positivity)
  have hneg : |-((M:ℝ)*u/4)| = M*u/4 := (abs_neg _).trans hpos
  refine occupations hk hm eq hx hl hall (E.cost D hl hu ha hb hpos (prices _ hpos))
    (E.cost D hl hu ha hb hneg (prices _ hneg)) (exp_pos _)
    (exp_le_one_iff.mpr ?_) ?_
  · have hn : 0 ≤ (M:ℝ)*u := by positivity
    linarith
  · rw [← Real.exp_nat_mul]
    congr 1
    ring

end Expansion
end Monitoring.Twist

