import BondConditioned
import SearchLineBlock
import SearchFull
import OddDecay

/-! Identification of the two physical prices with the charges of
the graph and chain searches. This identity includes isolated sites. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Bond MeasureTheory Matrix Frame Clip Sector Twist
variable {E H : Type*} [DecidableEq E]
    {x h ν a : ℝ} {edge sig : H → Finset E} {l : List E} {i : H}

def localCharge (edge sig : H → Finset E) (x h ν a : ℝ) (i : H) :=
  signedRate edge sig (adjusted x h ν a) (Real.exp (-a*(1/(2*a))))
    (21/20) (reduced x) i * ((20/21)^(edge i).card * (20/21))

theorem localCharge_graph (Δ : ℕ) (h ν a : ℝ) (i : H) :
    localCharge edge sig (16*Δ) h ν a i =
      fullBlock edge sig Δ h ν a i * ((20/21)^(edge i).card * (20/21)) := rfl

theorem localCharge_chain (h ν a : ℝ) (i : H) :
    localCharge edge sig (105/4) h ν a i =
      lineBlock edge sig h ν a i * ((20/21)^(edge i).card * (20/21)) := rfl

theorem empty_price (he : edge i = ∅) :
    localCharge edge sig x h ν a i = Real.exp (-a*(1/(2*a))) := by
  rw [localCharge,signedRate,if_pos he,he,card_empty,pow_zero]
  ring

theorem active_price (hl : l.Nodup) (ht : edge i = l.toFinset) (hn : edge i ≠ ∅) :
    localCharge edge sig x h ν a i = Bond.polyCost (sig i) l (reduced x)
      (Bond.fullRate l (reduced x) h ν (1/(2*a))) := by
  rw [localCharge,signedRate,if_neg hn,ht,List.toFinset_card_of_nodup hl,
    Bond.polyCost,Bond.fullRate,Real.exp_nat_mul,adjusted,mul_pow]
  have h1 : (21/20:ℝ)^l.length * (20/21:ℝ)^l.length = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (Real.exp ((2*reduced x*h+2*((reduced x)^2+1/4)*ν)*(1/(2*a)))^l.length *
    Bond.profile (sig i) l.toFinset (reduced x)) * h1

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω}
    {ξ : Measure Λ} {k : ℕ} {J : Type*} [DecidableEq J] [Fintype J]

theorem local_empty {D : Type*} [DecidableEq D] [Fintype D] {φ γ m : ℝ}
    {U : Set Ω} {u v : Ω → ℂ} (p : D → Bool)
    (he : edge i = ∅) (ha : m + γ * Real.cos φ ^ 2 / 2 = a)
    (hu : Measurable u) (hv : Measurable v) (hu' : MeasurableSet U)
    (hm : μ.real U = Real.exp (-m*(1/(2*a))))
    (hn : ∀ ω ∈ U, ∃ y θ ψ : ℝ, u ω = localAmplitude γ (1/(2*a)) φ y θ (-1) ∧
      v ω = localAmplitude γ (1/(2*a)) φ y ψ 1)
    (hr : ∀ ω ∉ U, u ω * v ω = 0) (X : Matrix D D ℂ) :
    recordPrice μ (fun ω => Monitoring.readout p (u ω) (v ω) * parityBlock p true X *
      (Monitoring.readout p (u ω) (v ω))ᴴ) (localCharge edge sig x h ν a i * schmidtSum X) := by
  have hh := isolated_odd p hu hv hu' hm hn hr X
  rw [ha] at hh
  rw [empty_price he]
  exact hh

variable [IsProbabilityMeasure μ] [SFinite ξ] {K : (E → ℂ) → Ω × Λ → Mat k}

theorem local_active (hl : l.Nodup) (ht : edge i = l.toFinset) (hn : edge i ≠ ∅)
    (hr : 1 < reduced x) (hk : Conditional ξ l K (reduced x)
      (fullRate l (reduced x) h ν (1/(2*a)))) (he : ∀ y ∈ switches l, entrywise (K y))
    (X : Operator (Occ k × J)) :
    recordPrice (μ.prod ξ) (byParity (sig i) l (extension K X) 0)
      (localCharge edge sig x h ν a i * schmidtSum X) := by
  rw [active_price hl ht hn]
  exact hk.single _ hr hl he X

theorem local_twin (hl : l.Nodup) (ht : edge i = l.toFinset) (hn : edge i ≠ ∅)
    (hr : 1 < reduced x) (hk : Conditional ξ l K (reduced x)
      (fullRate l (reduced x) h ν (1/(2*a)))) (he : ∀ y ∈ switches l, entrywise (K y))
    (X : Twin k J) :
    recordPrice (μ.prod ξ) (fun ω => applyTwin (byParity (sig i) l (bondPair J K) 0 ω) X)
      (localCharge edge sig x h ν a i * schmidtSum X) := by
  rw [active_price hl ht hn]
  exact hk.twin _ hr hl he X

end Monitoring.Frontier