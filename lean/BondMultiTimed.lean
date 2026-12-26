import BondMultiSpan

/-! Uniform terminal control, including the empty suffix and a genuine
initial interval of independently sampled evolution. -/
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

variable {M : ℕ}

set_option maxHeartbeats 750000 in
theorem full_time_bound (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : T = 1/(2*a)) (hw : WienerInput ξ W T) (hj : Joint W)
    (hp : ∀ r < M, Bounds (P r) h ν (a-μ)) (he : 2*a*t ≤ (M:ℝ)+1) :
    let ρ := fullLaw M (m+n) J ξ μ T
    ∃ K : (Fin M → Sample (m+n) J Ω) → Mat (m+n), Sector.complete ρ K ∧
      strong ρ (fullWord (fun j r => expRecord (P r) W T j) M) K ∧
      ∀ β : ℝ, 0 < β → β ≤ 1/2 → ∀ Y : Matrix (Occ (m+n)) R ℂ,
        probabilityWeight Y = 1 →
        (∫ ω, observed m n β (K ω) Y ∂bornMeasure ρ (fun ω => K ω * Y)) ≤
        elapsedCost m n ends B β a t := by
  cases M with
  | zero =>
    let ρ := fullLaw 0 (m+n) J ξ μ T
    haveI := empty_full_probability (m+n) J ξ μ T
    have hc := one_complete (k:=m+n) ρ
    refine ⟨_,hc,by simp [strong,fullWord],fun β hβ hu Y hy => ?_⟩
    haveI := hc.probability hy
    have h1 : 2*a*t ≤ 1 := by simpa using he
    have hh' := (le_abs_self (trajectoryEntropy β (Clip.block m n ((1:Mat (m+n))*Y)))).trans
      (entropy_ceiling hβ hu _)
    rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    exact hh'.trans (short_cost B hβ hu h1)
  | succ N =>
    obtain ⟨K,hk,hs,_,hf⟩ := monitored_limit (R:=R) (N:=N) (P:=P)
      B h2 hh hn ha hm hμ ht hw hj (fun r hr => hp r (Nat.lt_succ_of_le hr))
    refine ⟨K,hk,hs,fun β hβ hu Y hy => ?_⟩
    have hl := hf β hβ Y hy
    simp only [min_eq_left hu] at hl
    exact hl.trans (elapsed_cost B hβ hu he)

set_option maxHeartbeats 950000 in
theorem time_bound (G : J → Device ends) (B : ℕ) (h2 : ∀ e, (ends e).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : Threshold ends x h ν a)
    (hμ : 0 ≤ μ) (ht : T = 1/(2*a)) (hw : WienerInput ξ W T) (hj : Joint W)
    (hp : ∀ r < M, Bounds (P r) h ν (a-μ)) (hs : 0 ≤ s) (hs' : s ≤ T)
    (he : t = s + M*T) :
    let ρ := intervalLaw M (m+n) J ξ μ s T
    ∃ K : (Sample (m+n) J Ω × (Fin M → Sample (m+n) J Ω)) → Mat (m+n),
      Sector.complete ρ K ∧
      strong ρ (joinedWord M (expRecord G W s) (fun j r => expRecord (P r) W T j)) K ∧
      strong ρ (joinedWord M (eulerRecord G W s) (fun j r => eulerRecord (P r) W T j)) K ∧
      ∀ α : ℝ, 0 < α → ∀ Y : Matrix (Occ (m+n)) R ℂ, probabilityWeight Y = 1 →
        (∫ ω, observed m n α (K ω) Y ∂bornMeasure ρ (fun ω => K ω * Y)) ≤
        elapsedCost m n ends B (min α (1/2)) a t := by
  have hT : 0 ≤ T := hs.trans hs'
  have ht' : 2*a*T = 1 := by rw [ht]; field_simp
  have he' : 2*a*t ≤ (M:ℝ)+1 := by
    rw [he,mul_add,← mul_assoc,mul_right_comm (2*a),ht']
    linarith only [ht',mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2*a by positivity)]
  obtain ⟨K,hk,hk',hk''⟩ := full_time_bound (R:=R) B h2 hh hn ha hm hμ ht hw hj hp he'
  obtain ⟨A,ha₀,ha₁,_⟩ := arbitrary_interval_limit G hs (hw.down hs') hj μ
  have hc := Refine.complete_prod ha₀ hk
  have hm' := joined_euler_match M G P hs hs' hw hj μ
  have hu := strong_product ha₀ hk (euler_match G hs (hw.down hs') hj μ).complete
    (full_euler_match M P hT hw hj μ).complete ha₁ hk'
  exact ⟨_,hc,hu,hm'.strong hc.1 hu,fun α hα _ hy => prepend_order ha₀ hk hα
    (hk'' _ (lt_min hα (by norm_num)) (min_le_right _ _)) hy⟩

end Monitoring.Bond
