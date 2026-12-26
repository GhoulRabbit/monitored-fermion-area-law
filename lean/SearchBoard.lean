import SearchColour

/-! Two-port ledgers from a fixed key and local incidence data. The
upper and lower faces of a block use the same sign selection rule. -/
noncomputable section
namespace Monitoring.Frontier
open Finset Search Search.Ports Bond
open scoped Classical
variable {E V H P : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    [Fintype H] [DecidableEq P]
    {ends : E → Finset V} {edge sig : H → Finset E} {mask : H → Finset V}
    {A : Ports H P} {Δ : ℕ} {h ν a x : ℝ} {p : H → ℝ}

omit [Fintype H] [Fintype E] in
theorem signed_nonneg {R z d r : ℝ} (hr : 1 < R) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hu : 0 ≤ r) (i : H) : 0 ≤ signedRate edge sig z d r R i := by
  unfold signedRate
  apply mul_nonneg hu
  split
  · exact hd
  exact mul_nonneg (pow_nonneg hz _) (Bond.profile_nonneg _ _ hr)

namespace Blocks
variable (S : Blocks ends edge sig mask)

theorem graph (hf : S.feeds A) (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ Δ) (hΔ : 1 ≤ Δ)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a) :
    FullGrid ends Δ edge sig mask A (fullBlock edge sig Δ h ν a) a h ν := by
  have hR := (adjusted_graph hΔ hh hn ha hm).1
  exact ⟨h2,hd,hΔ,hh,hn,ha,hm,fun _ => le_rfl,
    fun i => signed_nonneg hR (by unfold adjusted; positivity) (Real.exp_pos _).le
      (by norm_num) i,S.supplies hf⟩

theorem chain (hf : S.feeds A) (h2 : ∀ e, (ends e).card ≤ 2)
    (hd : ∀ x, (incident ends x).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a) (hm : (105/2)*h+(11025/8)*ν ≤ a) :
    LineGrid ends edge sig mask A (lineBlock edge sig h ν a) a h ν := by
  have hR := (adjusted_chain hh hn ha hm).1
  exact ⟨h2,hd,hh,hn,ha,hm,fun _ => le_rfl,
    fun i => signed_nonneg hR (by unfold adjusted; positivity) (Real.exp_pos _).le
      (by norm_num) i,S.supplies hf⟩

def stamp (e : E) (n : ℕ) (i : H) := e ∈ edge i ∧ S.level i = n

omit [Fintype E] [DecidableEq P] in
theorem stamp_signed {v : V} {e : E} (he : v ∈ ends e) (n : ℕ) :
    Signed ends v (univ.filter (S.stamp e n)) edge sig mask := by
  apply S.signed (n:=n)
  · intro i hi
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,(mem_filter.mp hi).2.1,he⟩)
  exact fun _ hi => (mem_filter.mp hi).2.2

theorem stamp_graph (g : FullGrid ends Δ edge sig mask A p a h ν)
    {v : V} {e : E} (he : v ∈ ends e) (n : ℕ) : Ports.mass p (S.stamp e n) ≤ 1449/2000 := by
  have hh := ((S.stamp_signed he n).full g.pairs g.degree g.bound g.h_nn
    g.noise_nn g.monitor g.rates (fun i _ => g.price i)).2
    (fun _ hi => nonempty_iff_ne_empty.mp ⟨e,(mem_filter.mp hi).2.1⟩)
  rwa [sum_filter] at hh

theorem stamp_chain (g : LineGrid ends edge sig mask A p a h ν)
    {v : V} {e : E} (he : v ∈ ends e) (n : ℕ) : Ports.mass p (S.stamp e n) ≤ 1449/2000 := by
  have hh := ((S.stamp_signed he n).line g.pairs g.degree g.h_nn
    g.noise_nn g.monitor g.rates (fun i _ => g.price i)).2
    (fun _ hi => nonempty_iff_ne_empty.mp ⟨e,(mem_filter.mp hi).2.1⟩)
  rwa [sum_filter] at hh

end Blocks
end Monitoring.Frontier