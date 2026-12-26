import BondMultiDrive

/-! Integrated drift, variance and monitoring along a prefix.
Each bound follows by addition over the elapsed time. -/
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

def Paid (ends : I → Occ k) (ξ : Measure Ω) (K : (I → ℂ) → Ω → Mat k)
    (h ν g u : ℝ) (H : Occ k) : Prop :=
  ∃ d v p, Ready ends ξ K d v p H ∧ (∀ e, d e ≤ h*u) ∧ (∀ e, v e ≤ ν*u) ∧ ∀ i, g*u ≤ p i

theorem Paid.idle [IsProbabilityMeasure ξ] (ends : I → Occ k) (h ν g : ℝ) :
    Paid ends ξ (fun _ _ => 1) h ν g 0 ∅ := by
  exact ⟨_,_,_,Ready.idle _ _,by simp⟩

theorem Paid.pull (hk : Paid ends ξ K h ν g u H) {f : Λ → Ω} (hf : MeasurePreserving f η ξ) :
    Paid ends η (fun y ω => K y (f ω)) h ν g u H := by
  obtain ⟨d,v,p,hk,ht⟩ := hk
  exact ⟨d,v,p,hk.pull hf,ht⟩

theorem Paid.fresh [SFinite ξ] [SFinite η]
    (hk : Paid ends ξ K h ν g u H) (hl : Paid ends η L h ν g r H') :
    Paid ends (ξ.prod η) (fun y ω => L y ω.2 * K y ω.1) h ν g (u+r) (H ∪ H') := by
  obtain ⟨d,v,p,hk,hd,hv,hp⟩ := hk
  obtain ⟨d',v',p',hl,hd',hv',hp'⟩ := hl
  refine ⟨_,_,_,hk.fresh hl,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [mul_add,add_comm]
    exact add_le_add (hd i) (hd' i)
  · rw [mul_add,add_comm]
    exact add_le_add (hv i) (hv' i)
  rw [mul_add,add_comm]
  exact add_le_add (hp' i) (hp i)

theorem Paid.project (i : Fin k) (ends : I → Occ k) (h ν g : ℝ) :
    Paid ends Measure.count (fun _ => jump i) h ν g 0 {i} :=
  ⟨0,0,0,Or.inl (.projection i),by simp⟩

def unitStep (F : Channels I J k) (u r : ℝ) (y : I → ℂ) :=
  Refine.word (coordinate fun j x => (F j u r).action (r-u) y (whiteStep (r-u) x)) (order J)

theorem Limits.step (hf : Limits ends F h ν g) (ht : u < r) :
    Paid ends (Measure.pi fun _ : J => white) (unitStep F u r) h ν g (r-u) ∅ := by
  have hp := sub_nonneg.mpr ht.le
  have hq := ready_order (F:=fun j y x => (F j u r).action (r-u) y (whiteStep (r-u) x))
    (fun j => (F j u r).unit_action (hf.valid j u r ht) hp)
  refine ⟨_,_,_,hq,fun e => ?_,fun e => ?_,fun i => ?_⟩
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_left (hf.drift u r ht e) hp
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    rw [mul_comm ν]
    exact mul_le_mul_of_nonneg_left (hf.noise u r ht e) hp
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [mul_comm g]
  exact mul_le_mul_of_nonneg_left (hf.exposure u r ht i) hp

end Monitoring.Bond
