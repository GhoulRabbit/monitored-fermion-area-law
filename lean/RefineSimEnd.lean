import RefineSimSelf

/-! # A simultaneous Itô cell on the common Gaussian space. -/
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

open scoped Classical
namespace RecordPair

def combined (D : J → Channel k) (u v : ℝ) : RecordPair k where
  Space := J → ℝ
  law := Measure.pi fun _ : J => white
  fine := word (coordinate (fun j x => (D j).pulse u v (whiteStep (v-u) x))) (order J)
  coarse := instant (coordinate (fun j x => (D j).euler u v (whiteStep (v-u) x))) (order J)

def costAt (D : J → Channel k) (T : ℝ) := chainCost k (fun j => baseCost (D j) T) (order J)

theorem combined_bound (D : J → Channel k) (h : u ≤ v) (ht : v-u ≤ T) :
    0 ≤ costAt D T ∧ (combined D u v).nearEuler (costAt D T * (v-u)^2) := by
  have ha := simultaneous_product (fun j => ito_order (D j) h ht) (sub_nonneg.mpr h) (order_nodup J)
  exact ⟨ha.pos,ha.pair⟩

theorem nearEuler.sim {p : RecordPair k}
    (h : p.nearEuler (Real.exp e - 1)) (D : J → Channel k)
    (hu : u ≤ v) (hw : v-u ≤ δ) (ht : δ ≤ T) :
    (p.append (combined D u v)).nearEuler
      (Real.exp (e + simCost D T * δ * (v-u)) - 1) := by
  obtain ⟨hc,hg⟩ := combined_bound D hu (hw.trans ht)
  have hp := AlmostPaired.prod h hg
  apply hp.mono
  rw [add_comm e (simCost D T * δ * (v-u))]
  apply (exp_step _ _).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  refine add_le_add ?_ le_rfl
  change dim k^2 * (costAt D T * (v-u)^2) ≤ (dim k ^ 2 * costAt D T) * δ * (v-u)
  rw [pow_two (v-u),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (sq_nonneg _) hc)) (sub_nonneg.mpr hu)

end RecordPair

omit [MeasurableSpace Ω] in
theorem Parses.combined {p : RecordPair k} (h : Parses W lamp t q n K L p)
    (D : J → Channel k) (ht : t n < t (n+1)) :
    Parses W lamp t q (n+1) (fun ω => Refine.slice D W (t n) (t (n+1)) ω * K ω)
      (fun ω => simSlice D W (t n) (t (n+1)) ω * L ω)
      (p.append (.combined D (t n) (t (n+1)))) := by
  obtain ⟨f,hf,hK,hL⟩ := h
  refine ⟨_,(hf.prod (MeasurePreserving.id _)).comp (splitOne_law J q n),?_,?_⟩
  · intro ω
    change (RecordPair.combined D (t n) (t (n+1))).fine
      (fun j => normalize (t (n+1)-t n) (W j (t (n+1)) ω-W j (t n) ω)) *
      p.fine (f (WienerRecord W lamp q n t ω)) = _
    rw [hK]
    congr 1
    apply word_point
    intro i _
    exact congrArg ((D i).pulse (t n) (t (n+1))) (step_normalize (sub_pos.mpr ht) _)
  · intro ω
    change (RecordPair.combined D (t n) (t (n+1))).coarse
      (fun j => normalize (t (n+1)-t n) (W j (t (n+1)) ω-W j (t n) ω)) *
      p.coarse (f (WienerRecord W lamp q n t ω)) = _
    rw [hL]
    congr 1
    change instant (coordinate (fun j x => (D j).euler (t n) (t (n+1))
      (whiteStep (t (n+1)-t n) x))) (order J)
      (fun j => normalize (t (n+1)-t n) (W j (t (n+1)) ω-W j (t n) ω)) = _
    rw [instant_sum _ _ (order_nodup J)]
    have ho : (order J).toFinset = univ := by ext j; simp [order]
    rw [ho,simSlice]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [coordinate,step_normalize (sub_pos.mpr ht)]


variable {M : ℝ}
def SimPrefix (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (lamp : ℕ → Ω → Bool)
    (δ M : ℝ) (q : ℕ) (u : ℝ) (K L : Ω → Mat k) : Prop :=
  ∃ (t : ℕ → ℝ) (n : ℕ) (p : RecordPair k), t 0 = 0 ∧ t n = u ∧
    (∀ i < n, t i < t (i+1)) ∧
    p.nearEuler (Real.exp (simCost D M * δ * u) - 1) ∧
    ∀ s : ℕ → ℝ, (∀ i ≤ n, s i = t i) → Parses W lamp s q n K L p

omit [MeasurableSpace Ω] in
theorem SimPrefix.initial (D : J → Channel k) (W : J → ℝ → Ω → ℝ)
    (lamp : ℕ → Ω → Bool) (δ M : ℝ) :
    SimPrefix D W lamp δ M 0 0 (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun _ => 0,0,RecordPair.initial k,rfl,rfl,fun i hi => by omega,?_,
    fun s _ => ⟨_,initial_law J,fun _ => rfl,fun _ => rfl⟩⟩
  rw [mul_zero,Real.exp_zero,sub_self]
  exact almost_self (one_complete (Measure.dirac ()))

omit [MeasurableSpace Ω] in
theorem SimPrefix.read (h : SimPrefix D W lamp δ M q u K L) (i : Fin k) :
    SimPrefix D W lamp δ M (q+1) u (fun ω => Bond.jump i (lamp q ω) * K ω)
      (fun ω => Bond.jump i (lamp q ω) * L ω) := by
  obtain ⟨t,n,p,h0,hu,ht,hp,hq⟩ := h
  exact ⟨t,n,_,h0,hu,ht,hp.read i,fun s hs => (hq s hs).read i⟩

omit [MeasurableSpace Ω] in
theorem simSlice_zero (D : J → Channel k) (W : J → ℝ → Ω → ℝ) (u : ℝ) :
    simSlice D W u u = fun _ => 1 := by
  funext ω
  have hz (i : J) : (D i).euler u u 0 = 1 := by
    simp only [Channel.euler,sub_self,itoPulse,itoValue,Complex.ofReal_zero,mul_zero,add_zero,
      Bond.rotate,diagonal_one,Matrix.mul_one,((D i).coeff u u).right]
  simp only [simSlice,hz,sub_self,Finset.sum_const_zero,add_zero]

omit [MeasurableSpace Ω] in
theorem SimPrefix.step (h : SimPrefix D W lamp δ M q u K L) (hu : u ≤ v) (hw : v-u ≤ δ) (hM : δ ≤ M) :
    SimPrefix D W lamp δ M q v (fun ω => Refine.slice D W u v ω * K ω)
      (fun ω => simSlice D W u v ω * L ω) := by
  rcases hu.eq_or_lt with he|he
  · subst v
    simpa only [slice_zero,simSlice_zero,Matrix.one_mul] using h
  obtain ⟨t,n,p,h0,ht,hc,hp,hq⟩ := h
  let z := fun i => if i ≤ n then t i else v
  have hz (i : ℕ) (hi : i ≤ n) : z i = t i := if_pos hi
  have ha : z n = u := (hz n le_rfl).trans ht
  have hb : z (n+1) = v := if_neg (by omega)
  refine ⟨z,n+1,p.append (.combined D u v),(hz 0 (by omega)).trans h0,hb,?_,?_,?_⟩
  · intro i hi
    by_cases hin : i = n
    · subst i; rwa [ha,hb]
    rw [hz i (by omega),hz (i+1) (by omega)]
    exact hc i (by omega)
  · rw [show simCost D M * δ * v = simCost D M * δ * u + simCost D M * δ * (v-u) by ring]
    exact hp.sim D he.le hw hM
  · intro s hs
    have hu' := (hs n (by omega)).trans ha
    have hv' := (hs (n+1) le_rfl).trans hb
    have ht' := (hq s (fun i hi => (hs i (by omega)).trans (hz i hi))).combined D
      (by rw [hu',hv']; exact he)
    rwa [hu',hv'] at ht'

theorem SimPrefix.estimate (h : SimPrefix D W lamp δ M q T K L)
    (hw : WienerLaw ξ W lamp q T) :
    AlmostPaired ξ K L (Real.exp (simCost D M * δ * T) - 1) := by
  obtain ⟨t,n,p,h0,hT,hs,hp,hq⟩ := h
  obtain ⟨f,hf,hK,hL⟩ := hq t (fun _ _ => rfl)
  have hg := hf.comp (hw n t h0.ge hT.le hs)
  rw [← funext hK,← funext hL]
  exact AlmostPaired.pull hp hg

omit [MeasurableSpace Ω] in
theorem SimPrefix.dyadic (h : SimPrefix D W lamp δ M q u K L)
    (l : ℕ) (hM : δ ≤ M) (hu : u ≤ v) (hw : mesh (v-u) l ≤ δ) :
    SimPrefix D W lamp δ M q v (fun ω => Refine.dyadic D W l u v ω * K ω)
      (fun ω => simDyadic D W l u v ω * L ω) := by
  induction l generalizing K L u v with
  | zero =>
    simp only [mesh,pow_zero,mul_one] at hw
    exact h.step hu hw hM
  | succ l ih =>
    obtain ⟨h₁,h₂⟩ := mid_bounds hu
    have he : mesh ((v-u)/2) l ≤ δ := by
      rw [mesh,pow_succ] at hw
      rw [mesh]
      linarith only [hw]
    have h₃ := ih h h₁ (by rw [half_left]; exact he)
    have h₄ := ih h₃ h₂ (by rw [half_right]; exact he)
    simp only [Refine.dyadic,simDyadic,Matrix.mul_assoc]
    exact h₄

omit [MeasurableSpace Ω] in
theorem SimPrefix.along (h : SimPrefix D W lamp (mesh T l) T q u K L)
    (hM : mesh T l ≤ T) (h0 : 0 ≤ u) (ht : u ≤ T) (hs : Ordered u T rs) :
    SimPrefix D W lamp (mesh T l) T (q+rs.length) T
      (fun ω => Refine.run D W lamp l T q u rs ω * K ω)
      (fun ω => simRun D W lamp l T q u rs ω * L ω) := by
  induction rs generalizing K L u q with
  | nil => exact h.dyadic l hM ht (mesh_bound h0 le_rfl l)
  | cons p rs ih =>
    obtain ⟨v,i⟩ := p
    obtain ⟨a,b,hv⟩ := hs.tail
    have hm := (h.dyadic l hM a (mesh_bound h0 b l)).read i
    have he := ih hm (h0.trans a) b hv
    rw [List.length_cons,show q+(rs.length+1) = q+1+rs.length by omega]
    simp only [Refine.run,simRun,Matrix.mul_assoc]
    exact he

theorem trajectory_sim (D : J → Channel k)
    (ht : 0 ≤ T) (hs : Ordered 0 T rs) (hw : WienerLaw ξ W lamp rs.length T) (l : ℕ) :
    AlmostPaired ξ (trajectory D W lamp T rs l) (simTrajectory D W lamp T rs l)
      (simErr D T l) := by
  have hm : mesh T l ≤ T := mul_le_of_le_one_right ht
    (pow_le_one₀ (by norm_num) (by norm_num))
  have he := (SimPrefix.initial D W lamp (mesh T l) T).along hm le_rfl ht hs
  simp only [zero_add,Matrix.mul_one] at he
  exact he.estimate hw


end Monitoring.Refine
