import SearchBoard

/-! The charge of all closed crossing components from one block
description. An assigned edge and time are chosen from the actual
occupied blocks. No weight assumption is made on the union of their
distinct starting sites. -/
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

def boundaryEdges (ends : E → Finset V) (paint : V → Bool) :=
  univ.filter (crosses ends paint)

structure Closed (S : Blocks ends edge sig mask) (D : Occupied A s)
    (M : ℕ) (paint : V → Bool) : Prop where
  across : ∀ c ∈ s, ∃ i ∈ D.parts c, ∃ j ∈ D.parts c, S.level i = 0 ∧
    ∃ x ∈ S.sites i, ∃ y ∈ S.sites j, paint x ≠ paint y
  near : ∀ c ∈ s, S.joined A (D.parts c)
  time : ∀ c ∈ s, ∀ i ∈ D.parts c, ∀ j ∈ D.parts c, ∀ b ∈ A.asks i, b ∈ A.gives j →
    S.level j ≤ S.level i+1
  valid : ∀ c ∈ s, ∀ i ∈ D.parts c, S.level i < M

namespace Closed
variable (Q : Closed S D M paint)

include Q in
omit [Fintype H] [Fintype E] [Inhabited H] in
theorem visits (c : C) (hc : c ∈ s) (i : H) (hi : i ∈ D.parts c) :
    S.level i+1 ≤ (D.parts c).card := by
  obtain ⟨x,hx,_,_,ht,_⟩ := Q.across c hc
  have hh := (D.good c hc).distance (L:=0) hx (fun _ => 1) (fun z t => t = S.level z+1)
    (fun _ h => h.trans_le (by simp [ht]))
    (fun u hu v hv b hb hg _ h =>
      ⟨S.level u+1,rfl,h.trans_le (Nat.succ_le_succ (Q.time c hc u hu v hv b hb hg))⟩)
    i hi _ rfl
  simpa using hh

include Q in
omit [Fintype H] [Fintype E] [Inhabited H] in
theorem witness (c : C) (hc : c ∈ s) :
    ∃ i ∈ D.parts c, ∃ e ∈ edge i, crosses ends paint e := by
  obtain ⟨x,hx,y,hy,_,a',ha,b',hb,hne⟩ := Q.across c hc
  exact S.crossing (D.good c hc) (Q.near c hc) hx hy ha hb hne

include Q in
theorem total (hp : Rates A p)
    (hstart : ∀ e, ∀ v ∈ ends e, ∀ n, Ports.mass p (S.stamp e n) ≤ 1449/2000)
    (hw : ∀ c ∈ s, w c ≤ (20/21:ℝ)^(D.parts c).card * D.value p c) :
    ∑ c ∈ s, w c ≤ (boundaryEdges ends paint).card * (1449/100) := by
  classical
  rcases s.eq_empty_or_nonempty with hs|hs
  · rw [hs,sum_empty]
    positivity
  obtain ⟨c,hc⟩ := hs
  obtain ⟨_,_,e,_,_⟩ := Q.witness c hc
  letI : Nonempty E := ⟨e⟩
  have hit (d : C) (hd : d ∈ s) : ∃ i e, i ∈ D.parts d ∧ e ∈ edge i ∧ crosses ends paint e := by
    obtain ⟨i,hi,b,hb,he'⟩ := Q.witness d hd
    exact ⟨i,b,hi,hb,he'⟩
  choose! x f hx hf he using hit
  let R : Crossings D p (boundaryEdges ends paint) M :=
    { edge := f
      time := fun d => S.level (x d)
      test := S.stamp
      cross := fun d hd => mem_filter.mpr ⟨mem_univ _,he d hd⟩
      valid := fun d hd => Q.valid d hd _ (hx d hd)
      uses := fun d hd => ⟨_,hx d hd,hf d hd,rfl⟩
      enough := fun d hd => Q.visits d hd _ (hx d hd)
      first := fun b hb n _ => by
        obtain ⟨v,hv,_⟩ := (mem_filter.mp hb).2
        exact hstart b v hv n }
  exact R.total hp hw

include Q in
theorem graph (g : FullGrid ends Δ edge sig mask A p a h ν)
    (hw : ∀ c ∈ s, w c ≤ (20/21:ℝ)^(D.parts c).card * D.value p c) :
    ∑ c ∈ s, w c ≤ (boundaryEdges ends paint).card * (1449/100) :=
  Q.total (Rates.of_graph g) (fun _ _ he => S.stamp_graph g he) hw

include Q in
theorem chain (g : LineGrid ends edge sig mask A p a h ν)
    (hw : ∀ c ∈ s, w c ≤ (20/21:ℝ)^(D.parts c).card * D.value p c) :
    ∑ c ∈ s, w c ≤ (boundaryEdges ends paint).card * (1449/100) :=
  Q.total (Rates.of_chain g) (fun _ _ he => S.stamp_chain g he) hw

end Closed
end Monitoring.Frontier