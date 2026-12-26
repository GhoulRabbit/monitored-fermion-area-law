import BondMultiArea

/-! A single limiting instrument works for all finite reference spaces,
orders, and distance caps. This allows the distance cap to be sent to infinity. -/
noncomputable section
namespace Monitoring.Bond
open Finset Search Search.Ports Twist Approximation MeasureTheory Matrix Real
open Frame Clip Sector Covariance Components Frontier Refine
open scoped Classical
variable {Ω : Type} {I R : Type*} {J : Type} [Fintype J] [Nonempty J] [DecidableEq I] [Fintype I]
    [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
    {m n N : ℕ} [NeZero (m+n)] {x h ν a T μ s t α : ℝ}
    {ξ : Measure Ω} [IsProbabilityMeasure ξ] {W : ℝ → Ω → ℝ}
    {ends : I → Occ (m+n)} {G : J → Device ends} {P : ℕ → J → Device ends}

universe u

section
variable {k : ℕ} {η : Measure Ω} {Z : ℕ → Ω → Mat k} {K L : Ω → Mat k}

theorem same_limit (hm : ∀ j, entrywise (Z j)) (hk : entrywise K) (hl : entrywise L)
    (hs : strong η Z K) (ht : strong η Z L) : K =ᵐ[η] L := by
  have he := tendstoInMeasure_ae_unique (hs.in_measure hm hk) (ht.in_measure hm hl)
  filter_upwards [he] with ω hw
  exact congrArg Matrix.of hw

omit [NeZero (m+n)] [DecidableEq R] in
theorem observed_congr {K L : Ω → Mat (m+n)} (he : K =ᵐ[η] L)
    (Y : Matrix (Occ (m+n)) R ℂ) (α : ℝ) :
    (∫ ω, observed m n α (K ω) Y ∂bornMeasure η (fun ω => K ω * Y)) =
    (∫ ω, observed m n α (L ω) Y ∂bornMeasure η (fun ω => L ω * Y)) := by
  have hm : bornMeasure η (fun ω => K ω * Y) = bornMeasure η (fun ω => L ω * Y) := by
    apply withDensity_congr_ae
    filter_upwards [he] with ω hw
    rw [hw]
  rw [hm]
  refine integral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [he] with ω hw
  rw [hw]

end

def expected (m n : ℕ) (η : Measure Ω) (K : Ω → Mat (m+n))
    (α : ℝ) (Y : Matrix (Occ (m+n)) R ℂ) :=
  ∫ ω, observed m n α (K ω) Y ∂bornMeasure η (fun ω => K ω * Y)

set_option maxHeartbeats 850000 in
theorem universal_time (G : J → Device ends) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hw : WienerInput ξ W (1/(2*a))) (hj : Joint W)
    (hp : ∀ r < countSlabs a t, Bounds (P r) h ν (a-μ)) :
    let ρ := timeLaw (m+n) J ξ μ a t
    ∃ K : window (m+n) J Ω a t → Mat (m+n), Sector.complete ρ K ∧
      strong ρ (exponentials G P W a t) K ∧ strong ρ (eulerSteps G P W a t) K ∧
      ∀ (R : Type u) [Fintype R] (α : ℝ), 0 < α →
        ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 → ∀ B : ℕ,
        expected m n ρ K α Y ≤ elapsedCost m n ends B (min α (1/2)) a t := by
  obtain ⟨K,hk,hs,he,_⟩ := at_time (R:=Unit) G 0 h2 hh hn ha hm hμ ht hw hj hp
  obtain ⟨hv,hw',_⟩ := span_valid ha ht
  have hm' := joined_euler_match (countSlabs a t) G P hv hw' hw hj μ
  refine ⟨K,hk,hs,he,?_⟩
  intro U inst α hα Y hy B
  obtain ⟨L,hl,hs',_,hb⟩ := at_time (R:=U) G B h2 hh hn ha hm hμ ht hw hj hp
  have eq := same_limit (fun j => (hm'.complete j).1) hk.1 hl.1 hs hs'
  exact (observed_congr eq Y α).trans_le (hb α hα Y hy)

end Monitoring.Bond
