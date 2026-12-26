import BondMultiTest

/-! A fixed projection on any isolated odd site kills the signed
term. The same proof handles either matrix action, without having
to choose one of the projection times in the chronological product. -/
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

open Filter Topology

theorem sum_exposure (S H : Occ k) {u : ℝ} {p : Fin k → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hp : ∀ i, u + (if i ∈ H then t else 0) ≤ p i) :
    S.card*u + (if Disjoint S H then 0 else t) ≤ ∑ i ∈ S, p i := by
  have he := sum_le_sum (s:=S) (fun i _ => hp i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  refine le_trans (add_le_add le_rfl ?_) he
  by_cases hd : Disjoint S H
  · rw [if_pos hd]
    exact sum_nonneg fun _ _ => by split <;> simp [ht]
  rw [if_neg hd]
  obtain ⟨i,hi,hh⟩ := not_disjoint_iff.mp hd
  have hu := single_le_sum (f:=fun i => if i ∈ H then t else 0)
    (s:=S) (fun _ _ => by dsimp only; split <;> simp [ht]) hi
  simpa [hh] using hu

variable [SFinite ξ]

theorem schedule.parameter (hk : schedule ends ξ K H h ν a ℓ)
    (hs : shield ends F T S) (hr : 1 < reduced x) (s : Finset I)
    (b : Bool) (X : Twin k J) (hx : oddOn S X) {t : ℝ} (ht : 0 ≤ t) :
    recordPrice ξ (evaluate F T s b K X)
      ((multiCharge F s S x h ν a * schmidtSum X) * Real.exp (S.card*ℓ) *
        Real.exp (-(if Disjoint S H then 0 else t))) := by
  obtain ⟨d,v,p,hg,hd,hv,hp⟩ := hk
  obtain ⟨q,hc,hq⟩ := hg.circuit t ht
  have hf := (hc.net (J:=J) (reduced x)).bill F T S hs
  have he (e : I) : spend (reduced x) d v e ≤ expense x h ν a := by
    unfold spend expense
    refine (add_le_add (mul_le_mul_of_nonneg_left (hd e) (by linarith : 0 ≤ 2*reduced x))
      (mul_le_mul_of_nonneg_left (hv e) (by positivity : 0 ≤ 2*((reduced x)^2+1/4)))).trans_eq ?_
    ring
  have hu : (∑ e ∈ F, spend (reduced x) d v e) ≤ F.card*expense x h ν a := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=F) (fun e _ => he e)
  have hv' := sum_exposure S H (u:=a*(1/(2*a))-ℓ) ht
    (p:=q) (fun i => (add_le_add (hp i) le_rfl).trans (hq i))
  have hz := hf.evaluate hr s b X hx
  refine ⟨hz.1,hz.2.1,hz.2.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub hu hv')) (profile_nonneg s F hr))
    (schmidt_nonneg X)).trans_eq ?_
  rw [combined_charge]
  rw [show F.card * expense x h ν a - (S.card*(a*(1/(2*a))-ℓ) +
      (if Disjoint S H then 0 else t)) =
      (F.card * expense x h ν a - S.card * (a*(1/(2*a)))) + S.card*ℓ +
      -(if Disjoint S H then 0 else t) by ring,Real.exp_add,Real.exp_add]
  ring

theorem schedule.price (hk : schedule ends ξ K H h ν a ℓ)
    (hs : shield ends F T S) (hr : 1 < reduced x) (s : Finset I)
    (b : Bool) (X : Twin k J) (hx : oddOn S X) :
    recordPrice ξ (evaluate F T s b K X)
      (if Disjoint S H then multiCharge F s S x h ν a * schmidtSum X *
        Real.exp (S.card*ℓ) else 0) := by
  have h0 := hk.parameter hs hr s b X hx (le_refl 0)
  by_cases hd : Disjoint S H
  · simpa [hd] using h0
  rw [if_neg hd]
  refine ⟨h0.1,h0.2.1,?_⟩
  let L := multiCharge F s S x h ν a * schmidtSum X * Real.exp (S.card*ℓ)
  have hl : Tendsto (fun t => L * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul L
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa only [if_neg hd,L] using (hk.parameter hs hr s b X hx ht).2.2

end Monitoring.Bond