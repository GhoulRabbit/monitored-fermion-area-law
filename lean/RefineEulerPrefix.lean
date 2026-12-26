import RefineEulerSplit

/-! # Prefixes of the coupled exact and Itô products. Future clock times are left free. -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
variable {D : J → Channel k} {u v a b : ℝ} {j l : ℕ} {rs : List (ℝ × Fin k)}

def EulerPrefix (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (δ : ℝ) (q : ℕ) (u : ℝ) (K L : Ω → Mat k) : Prop :=
  ∃ (t : ℕ → ℝ) (n : ℕ) (p : RecordPair k), t 0 = 0 ∧ t n = u ∧
    (∀ i < n, t i < t (i+1)) ∧
    p.nearEuler (Real.exp (eulerCost D * δ * u) - 1) ∧
    ∀ s : ℕ → ℝ, (∀ i ≤ n, s i = t i) → Parses W lamp s q n K L p

omit [MeasurableSpace Ω] in
theorem EulerPrefix.initial (D : J → Channel k) (W : J → ℝ → Ω → ℝ)
    (lamp : ℕ → Ω → Bool) (δ : ℝ) :
    EulerPrefix D W lamp δ 0 0 (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun _ => 0,0,RecordPair.initial k,rfl,rfl,fun i hi => by omega,?_,
    fun s _ => ⟨_,initial_law J,fun _ => rfl,fun _ => rfl⟩⟩
  rw [mul_zero,Real.exp_zero,sub_self]
  exact almost_self (one_complete (Measure.dirac ()))

omit [MeasurableSpace Ω] in
theorem EulerPrefix.read (h : EulerPrefix D W lamp δ q u K L) (i : Fin k) :
    EulerPrefix D W lamp δ (q+1) u (fun ω => Bond.jump i (lamp q ω) * K ω)
      (fun ω => Bond.jump i (lamp q ω) * L ω) := by
  obtain ⟨t,n,p,h0,hu,ht,hp,hq⟩ := h
  exact ⟨t,n,_,h0,hu,ht,hp.read i,fun s hs => (hq s hs).read i⟩

omit [MeasurableSpace Ω] in
theorem eulerSlice_zero (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u : ℝ) :
    eulerSlice D W u u = fun _ => 1 := by
  unfold eulerSlice
  induction order J with
  | nil => rfl
  | cons j l ih =>
    simp only [word,ih]
    simp only [Channel.euler,sub_self,itoPulse,itoValue,Complex.ofReal_zero,mul_zero,add_zero,
      Bond.rotate,diagonal_one,Matrix.mul_one,((D j).coeff u u).right]

omit [MeasurableSpace Ω] in
theorem EulerPrefix.step (h : EulerPrefix D W lamp δ q u K L) (hu : u ≤ v) (hw : v-u ≤ δ) :
    EulerPrefix D W lamp δ q v (fun ω => Refine.slice D W u v ω * K ω)
      (fun ω => eulerSlice D W u v ω * L ω) := by
  rcases hu.eq_or_lt with he|he
  · subst v
    simpa only [slice_zero,eulerSlice_zero,Matrix.one_mul] using h
  obtain ⟨t,n,p,h0,ht,hc,hp,hq⟩ := h
  let z := fun i => if i ≤ n then t i else v
  have hz (i : ℕ) (hi : i ≤ n) : z i = t i := if_pos hi
  have ha : z n = u := (hz n le_rfl).trans ht
  have hb : z (n+1) = v := if_neg (by omega)
  refine ⟨z,n+1,p.append (.affine D u v),(hz 0 (by omega)).trans h0,hb,?_,?_,?_⟩
  · intro i hi
    by_cases hin : i = n
    · subst i; rwa [ha,hb]
    rw [hz i (by omega),hz (i+1) (by omega)]
    exact hc i (by omega)
  · rw [show eulerCost D * δ * v = eulerCost D * δ * u + eulerCost D * δ * (v-u) by ring]
    exact hp.step D he.le hw
  · intro s hs
    have hu' := (hs n (by omega)).trans ha
    have hv' := (hs (n+1) le_rfl).trans hb
    have ht' := (hq s (fun i hi => (hs i (by omega)).trans (hz i hi))).affine D
      (by rw [hu',hv']; exact he)
    rwa [hu',hv'] at ht'

theorem EulerPrefix.estimate (h : EulerPrefix D W lamp δ q T K L)
    (hw : WienerLaw ξ W lamp q T) :
    AlmostPaired ξ K L (Real.exp (eulerCost D * δ * T) - 1) := by
  obtain ⟨t,n,p,h0,hT,hs,hp,hq⟩ := h
  obtain ⟨f,hf,hK,hL⟩ := hq t (fun _ _ => rfl)
  have hg := hf.comp (hw n t h0.ge hT.le hs)
  rw [← funext hK,← funext hL]
  exact AlmostPaired.pull hp hg


end Monitoring.Refine
