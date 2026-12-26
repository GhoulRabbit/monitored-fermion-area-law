import RefineExtend

/-! # Every adjacent pair of dyadic resolutions is a coupled grid -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ}

def Segment (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (δ : ℝ) (q : ℕ) (u : ℝ) (K L : Ω → Mat k) (r : ℝ) : Prop :=
  ∃ (t : ℕ → ℝ) (n : ℕ), 0 ≤ t 0 ∧ t n = u ∧
    (∀ i < n, t i < t (i+1)) ∧ Grid D W lamp t δ q n K L r

def gapCost (D : J → Channel k) (j l : ℕ) :=
  levels (fun a b => levels (localCost D a b) j a b) l

def mesh (T : ℝ) (l : ℕ) := T * ((1:ℝ)/2)^l

omit [MeasurableSpace Ω] in
theorem Segment.initial (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (δ : ℝ) : Segment D W lamp δ 0 0 (fun _ => 1) (fun _ => 1) 0 :=
  ⟨fun _ => 0,0,le_rfl,rfl,fun _ h => by omega,.start⟩

omit [MeasurableSpace Ω] in
theorem Segment.read (h : Segment D W lamp δ q u K L r) (i : Fin k) :
    Segment D W lamp δ (q+1) u (fun ω => Bond.jump i (lamp q ω) * K ω)
      (fun ω => Bond.jump i (lamp q ω) * L ω) r := by
  obtain ⟨t,n,h0,ht,hs,hg⟩ := h
  exact ⟨t,n,h0,ht,hs,hg.read i⟩

omit [MeasurableSpace Ω] in
theorem Segment.extend (h : Segment D W lamp δ q u K L r) (j : ℕ) (hu : u ≤ v)
    (hw : v-u ≤ δ) :
    Segment D W lamp δ q v (fun ω => dyadic D W j u v ω * K ω)
      (fun ω => Refine.slice D W u v ω * L ω) (r+levels (localCost D u v) j u v) := by
  obtain ⟨t,n,h0,ht,hs,hg⟩ := h
  obtain ⟨s,m,he,hv,hs',hp,hc⟩ := extend_grid D W u v j hu ht hs
  have hn := (he n le_rfl).trans ht
  have ha := (hg.congr he).cell m (by rw [hn,hv]; exact hw)
  rw [hp,budget_cost,hn,hv,hc] at ha
  exact ⟨s,n+m,by rw [he 0 (by omega)]; exact h0,hv,hs',ha⟩

omit [MeasurableSpace Ω] in
theorem Segment.dyadic (h : Segment D W lamp δ q u K L r) (j l : ℕ) (hu : u ≤ v)
    (hw : mesh (v-u) l ≤ δ) :
    Segment D W lamp δ q v (fun ω => Refine.dyadic D W (j+l) u v ω * K ω)
      (fun ω => Refine.dyadic D W l u v ω * L ω) (r+gapCost D j l u v) := by
  induction l generalizing K L u v r with
  | zero =>
    simp only [mesh,pow_zero,mul_one] at hw
    exact h.extend j hu hw
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := mid_bounds hu
    have he : mesh ((v-u)/2) l ≤ δ := by
      rw [mesh,pow_succ] at hw
      rw [mesh]
      linarith only [hw]
    have h₃ := ih h h₁ (by rw [half_left]; exact he)
    have h₄ := ih h₃ h₂ (by rw [half_right]; exact he)
    simp only [Nat.add_succ,Refine.dyadic,gapCost,levels,Matrix.mul_assoc]
    simpa only [gapCost,add_assoc] using h₄

end Monitoring.Refine
