import BondMultiAverage

/-! A random schedule of projections. The no-ring law for subsets
will be supplied by independent single-site clocks. The conditional
record measures contain the unweighted projection labels. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier
open scoped Classical
variable {k n : ℕ} {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {η : ℕ → Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {x h ν a : ℝ} {F T : Finset I} {S : Occ k}
    {A : ℕ → Finset I} {U : ℕ → (I → ℂ) → Ω → Mat k}
    {g : Tape k I n} {t : Finset (Key n k I)} {c : Key n k I}
variable {ℓ : ℝ} {H : Occ k}

open ProbabilityTheory Refine

def absent {Λ : Type} (H : Λ → Occ k) (S : Occ k) : Set Λ := {z | Disjoint S (H z)}

def clockLayer (ends : I → Occ k) (ξ : Measure Ω) (K : (I → ℂ) → Ω → Mat k) (h ν a : ℝ) : Prop :=
  (∀ y, entrywise (K y)) ∧ ∃ (Λ : Type) (_ : MeasurableSpace Λ) (ρ : Measure Λ)
      (κ : Kernel Λ Ω) (clock : Ω → Λ) (H : Λ → Occ k) (ℓ : ℝ)
      (L : Λ → (I → ℂ) → Ω → Mat k),
    IsProbabilityMeasure ρ ∧ (∀ z, SFinite (κ z)) ∧ ξ = κ ∘ₘ ρ ∧
    (∀ z, ∀ᵐ ω ∂κ z, clock ω = z) ∧
    (∀ y ω, K y ω = L (clock ω) y ω) ∧
    (∀ S, MeasurableSet (absent H S) ∧ ρ.real (absent H S) = Real.exp (-(S.card*ℓ))) ∧
    ∀ z, schedule ends (κ z) (L z) (H z) h ν a ℓ

theorem schedule.net (hk : schedule ends ξ K H h ν a ℓ) :
    ∃ d p, Net Unit ends 0 ξ K d p := by
  obtain ⟨_,_,_,hp,_⟩ := hk
  obtain ⟨_,hc,_⟩ := hp.circuit 0 le_rfl
  exact ⟨_,_,hc.net 0⟩

theorem clockLayer.word (hk : clockLayer ends ξ K h ν a) : gates ends K := by
  obtain ⟨_,Λ,_,ρ,κ,clock,H,ℓ,L,_,_,_,_,he,_,hp⟩ := hk
  intro ω
  obtain ⟨_,_,hN⟩ := (hp (clock ω)).net
  obtain ⟨w,hw,hy⟩ := hN.word ω
  exact ⟨w,hw,fun y => (he y ω).trans (hy y)⟩

theorem clockLayer.complete (hk : clockLayer ends ξ K h ν a) (A : Finset I) :
    Sector.complete ξ (K (activate A)) := by
  obtain ⟨hm,Λ,_,ρ,κ,clock,H,ℓ,L,hρ,_,rfl,hc,he,_,hp⟩ := hk
  letI := hρ
  apply average_complete (hm _)
  refine Filter.Eventually.of_forall (fun z => ?_)
  obtain ⟨_,_,hN⟩ := (hp z).net
  refine complete_ae (hm _) ?_ (hN.complete A)
  filter_upwards [hc z] with ω hω
  rw [he,hω]

theorem clockLayer.price (hk : clockLayer ends ξ K h ν a)
    (hs : shield ends F T S) (hr : 1 < reduced x) (s : Finset I)
    (b : Bool) (X : Twin k J) (hx : oddOn S X) :
    recordPrice ξ (evaluate F T s b K X) (multiCharge F s S x h ν a * schmidtSum X) := by
  obtain ⟨hm,Λ,_,ρ,κ,clock,H,ℓ,L,hρ,hκ,rfl,hc,he,hE,hp⟩ := hk
  letI := hρ
  have hm' := evaluate_entries F T s b hm X
  apply average_event hm' (hE S).1 (hE S).2
  refine Filter.Eventually.of_forall (fun z => ?_)
  haveI : SFinite (κ z) := hκ z
  have hz := (hp z).price hs hr s b X hx
  simp only [Set.indicator,absent,Set.mem_setOf_eq]
  refine cost_ae hm' ?_ hz
  filter_upwards [hc z] with ω hω
  exact evaluate_point (fun y => by rw [he,hω]) F T s b X

end Monitoring.Bond