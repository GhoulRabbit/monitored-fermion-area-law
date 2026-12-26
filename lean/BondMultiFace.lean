import BondMultiCircuit

/-! The estimates on the complex torus recover the layer charges
for both actions after summing the exterior. -/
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

theorem circuitLayer.flow (hK : circuitLayer ends ξ K h ν a) (hr : 1 < reduced x)
    (hs : shield ends F T S) :
    ∃ c p, Flow J ξ F (reduced x) S (fun y => K (clamp F T y)) c p ∧
      c ≤ F.card * expense x h ν a ∧ S.card * (a*(1/(2*a))) ≤ p := by
  obtain ⟨d,v,p,hc,hd,hv,hp⟩ := hK
  refine ⟨_,_,(hc.net (J:=J) (reduced x)).bill F T S hs,?_,?_⟩
  · have he (e : I) : spend (reduced x) d v e ≤ expense x h ν a := by
      unfold spend expense
      refine (add_le_add (mul_le_mul_of_nonneg_left (hd e) (by linarith : 0 ≤ 2*reduced x))
        (mul_le_mul_of_nonneg_left (hv e) (by positivity : 0 ≤ 2*((reduced x)^2+1/4)))).trans_eq ?_
      ring
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=F) (fun e _ => he e)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (fun i _ => hp i)

variable [Fintype I]

theorem solo_shield (ends : I → Occ k) (V : Occ k) (F A : Finset I) :
    shield ends F (A \ touched ends V) (solo ends V F) := by
  intro x hx e he hi
  rcases mem_union.mp he with h|h
  · exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨e,h,hi⟩)
  exact (mem_sdiff.mp h).2 (mem_touched.mpr ⟨x,(mem_sdiff.mp hx).1,hi⟩)

omit [Fintype I] in
theorem multi_nonneg (F s : Finset I) (S : Occ k) (h ν a : ℝ) (hr : 1 < reduced x) :
    0 ≤ multiCharge F s S x h ν a := by
  rw [combined_charge]
  exact mul_nonneg (profile_nonneg _ _ hr) (Real.exp_pos _).le

theorem circuitLayer.slice [SFinite ξ] (hK : circuitLayer ends ξ K h ν a)
    (hr : 1 < reduced x) (A : Finset I) (V : Occ k) (u : Face k I)
    (ho : solo ends V (u.1.1 ∩ touched ends V) ⊆ V ∩ u.2.2) (X : Twin k J) :
    recordPrice ξ (fun ω => applyTwin (slice J A (touched ends V) V u K ω) X)
      (multiCharge (u.1.1 ∩ touched ends V) (u.1.2 ∩ touched ends V)
        (solo ends V (u.1.1 ∩ touched ends V)) x h ν a * schmidtSum X) := by
  let F := u.1.1 ∩ touched ends V
  have hd : Disjoint F (A \ touched ends V) :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 (mem_inter.mp he).2
  obtain ⟨_,_,hf,hc,hp⟩ := hK.flow (J:=J) hr (solo_shield ends V F A)
  unfold Bond.slice
  apply through_price _ _ _ (multi_nonneg _ _ _ _ _ _ hr)
  intro Y hy
  exact hf.twin hd hr hc hp _ Y (fun i hi => hy _ (ho hi))

end Monitoring.Bond