import SearchBoundary
import BondCharge

/-! Compensate each closed component by a spatial distance, using
any integer-valued potential of variation at most one along edges.
This includes the graph distance to the other side of the cut on
each connected component. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports
open scoped Classical
variable {E V H P C : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    [Fintype H] [DecidableEq H] [DecidableEq P] [Inhabited H]
    {ends : E → Finset V} {edge sig : H → Finset E} {mask : H → Finset V}
    {A : Ports H P} {s : Finset C} {M Δ : ℕ} {h ν a : ℝ} {p : H → ℝ}
    {D : Occupied A s} {S : Blocks ends edge sig mask} {paint : V → Bool}
    {w : C → ℝ}

variable {d : C → ℕ}

def Separation (S : Blocks ends edge sig mask) (D : Occupied A s) (d : C → ℕ) : Prop :=
  ∀ c ∈ s, ∃ f : V → ℕ, Nearest ends f ∧
    ∃ i ∈ D.parts c, ∃ j ∈ D.parts c, ∃ x ∈ S.sites i, ∃ y ∈ S.sites j, f x + d c ≤ f y

namespace Closed
variable (Q : Closed S D M paint)

include Q in
omit [Fintype H] [Fintype E] [Inhabited H] in
theorem distance (hd : Separation S D d) (c : C) (hc : c ∈ s) :
    d c ≤ ∑ i ∈ D.parts c, (edge i).card := by
  obtain ⟨f,hf,i,hi,j,hj,x,hx,y,hy,hh⟩ := hd c hc
  let g : Geometry A (D.parts c) (fun i => (edge i).card)
      (fun i => (S.sites i).image f) S.level :=
    { span := fun x _ => (S.attached x).pos hf
      link := fun u hu v hv p hp hq => by
        obtain ⟨z,hz,hz'⟩ := Q.near c hc u hu v hv p hp hq
        exact ⟨⟨f z,mem_image_of_mem _ hz,mem_image_of_mem _ hz'⟩,Q.time c hc u hu v hv p hp hq⟩ }
  have h := g.space (D.good c hc) hi (mem_image_of_mem f hx)
    ⟨j,hj,f y,mem_image_of_mem f hy,hh⟩
  rw [Nat.add_sub_cancel_left] at h
  exact h

omit [Fintype H] [Fintype E] [Inhabited H] [DecidableEq E] in
theorem compensated {p : H → ℝ} (hp : ∀ i, 0 ≤ p i) {c : C}
    (hd : d c ≤ ∑ i ∈ D.parts c, (edge i).card) :
    (21/20:ℝ)^d c *
      (∏ i ∈ D.parts c, p i * ((20/21:ℝ)^(edge i).card * (20/21))) ≤
    (20/21:ℝ)^(D.parts c).card * D.value p c := by
  rw [discounts_equal]
  have hq : (21/20:ℝ)^d c *
      (20/21:ℝ)^(∑ i ∈ D.parts c, (edge i).card) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 20/21)
      (by norm_num) hd) (by positivity : 0 ≤ (21/20:ℝ)^d c)).trans_eq
    rw [← mul_pow]; norm_num
  have hh := mul_le_mul_of_nonneg_right hq
    (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 20/21) (D.parts c).card) (D.value_nn hp c))
  rw [one_mul] at hh
  unfold Occupied.value at hh ⊢
  ring_nf at hh ⊢
  exact hh

include Q in
theorem graph_charge (hd : Separation S D d) (hf : S.feeds A) (h2 : ∀ e, (ends e).card ≤ 2)
    (hg : ∀ x, (incident ends x).card ≤ Δ) (hΔ : 1 ≤ Δ)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a) :
    ∑ c ∈ s, (21/20:ℝ)^d c * (∏ i ∈ D.parts c, localCharge edge sig (16*Δ) h ν a i) ≤
      (boundaryEdges ends paint).card * (1449/100) := by
  let g := S.graph hf h2 hg hΔ hh hn ha hm
  exact Q.graph g (fun c hc => compensated g.nonneg (Q.distance hd c hc))

include Q in
theorem chain_charge (hd : Separation S D d) (hf : S.feeds A) (h2 : ∀ e, (ends e).card ≤ 2)
    (hg : ∀ x, (incident ends x).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : (105/2)*h+(11025/8)*ν ≤ a) :
    ∑ c ∈ s, (21/20:ℝ)^d c * (∏ i ∈ D.parts c, localCharge edge sig (105/4) h ν a i) ≤
      (boundaryEdges ends paint).card * (1449/100) := by
  let g := S.chain hf h2 hg hh hn ha hm
  exact Q.chain g (fun c hc => compensated g.nonneg (Q.distance hd c hc))

end Closed
end Monitoring.Frontier