import BondMultiFace
import RowLayer

/-! The same finite circuit bounds the whole marked family in
the two-copy instrument and the selected component of a covariance
row. No tensor factorization of a multi-block signed operator is used. -/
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

variable [Fintype I]

theorem circuitLayer.row [SFinite ξ] (hK : circuitLayer ends ξ K h ν a)
    (hr : 1 < reduced x) (A : Finset I) (V : Occ k) (u : Face k I)
    (ho : solo ends V (u.1.1 ∩ touched ends V) ⊆ V ∩ u.2.2) (X : Twin k Unit) :
    recordPrice ξ (fun ω => applyTwin (Row.slice A (touched ends V) V u K ω) X)
      (multiCharge (u.1.1 ∩ touched ends V) (u.1.2 ∩ touched ends V)
        (solo ends V (u.1.1 ∩ touched ends V)) x h ν a * schmidtSum X) := by
  let F := u.1.1 ∩ touched ends V
  have hd : Disjoint F (A \ touched ends V) :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 (mem_inter.mp he).2
  obtain ⟨_,_,hf,hc,hp⟩ := hK.flow (J:=Unit) hr (solo_shield ends V F A)
  apply Row.slice_price (multi_nonneg _ _ _ _ _ _ hr)
  intro Y hy
  exact hf.single hd hr hc hp _ Y (fun i hi => hy _ (ho hi))

variable [NeZero k] [∀ j, SFinite (η j)]

theorem twin_circuit (hr : 1 < reduced x) (hu : ∀ j, circuitLayer ends (η j) (U j) h ν a) :
    layerPrice J ends A U n η x h ν a := by
  intro g hg t ht _ m hm X
  have hb := balanced_of_live (fun j => (hu j).word.flip) hg
  have hs := ((tape J A U n).survive hg).1
  let j : Fin (n+1) := ⟨m,by omega⟩
  have ho := solo_odd hb (symmetric_step ends hs) ht j
  have he := layer_charge_eq hb hs ht j x h ν a
  dsimp only [j] at he
  rw [he]
  exact (hu m).slice hr (A m) _ (read n g m) ho X

theorem row_circuit (hr : 1 < reduced x) (hu : ∀ j, circuitLayer ends (η j) (U j) h ν a) :
    Row.layerPrice ends A U n η x h ν a := by
  intro g hg c hc m hm X
  have hb := Row.balanced_of_live (fun j => (hu j).word.flip) hg
  have hs := Row.tape_mem hg
  have ht : ({c} : Finset (Key n k I)) ⊆ marks ends univ g := singleton_subset_iff.mpr hc
  let j : Fin (n+1) := ⟨m,by omega⟩
  have ho := solo_odd hb (symmetric_step ends hs) ht j
  have he := layer_charge_eq hb hs ht j x h ν a
  dsimp only [j] at he ho
  simp only [footprint,singleton_biUnion] at he ho
  rw [he]
  exact (hu m).row hr (A m) _ (read n g m) ho X

end Monitoring.Bond