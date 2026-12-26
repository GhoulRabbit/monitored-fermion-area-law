import RefineError

/-!
# Comparison from coupled complete records

The physical grid estimate is proved for the endpoint itself by summing
mixed Gram defects. To enter the existing energy interface we encode that
endpoint bound on an auxiliary unit interval with linear interpolation.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}


theorem interpolate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {x : Lp H 2 ξ} (n : ℕ) (he : ‖x‖ ^ 2 ≤ e) :
    TimeGrid.localGrid x 0 1 (1 / ((n:ℝ)+1)) e := by
  let t := 1 / ((n:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have hm : (↑(n+1:ℕ) : ℝ) * t = 1 := by
    unfold t
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
  have hr := (sq_nonneg _).trans he
  let w := t • x
  have hw : ‖w‖ ^ 2 ≤ t * (t * e) := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow, ← mul_assoc,sq t]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ⟨n+1,fun _ => t,fun _ => t * e,fun j => (j:ℝ) • w,?_,?_,?_,?_,?_,?_⟩
  · simp
  · change ((n+1:ℕ):ℝ) • (t • x) = x
    rw [smul_smul,hm,one_smul]
  · rw [sum_const,card_range,nsmul_eq_mul,hm]
  · rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,hm,one_mul]
  · exact fun _ _ => ⟨ht.le,hu,le_rfl,mul_nonneg ht.le hr⟩
  · intro j _
    refine Or.inr ⟨ht,⟨inferInstance,Set.mem_Iic.mpr le_rfl⟩,0,w,?_,?_⟩
    · refine ⟨Lp.aestronglyMeasurable _,?_,?_,?_,?_⟩
      · simp
      · simp [TimeGrid.past]
      · rw [zero_mul,zero_add]
        exact hw.trans (mul_le_of_le_one_left (mul_nonneg ht.le hr) hu)
      · rw [zero_mul,zero_add]
        exact (pow_le_pow_left₀ (norm_nonneg (TimeGrid.past le_rfl w))
          (norm_condExpL2_le (𝕜:=ℝ) le_rfl w) 2).trans hw
    · change ‖((j+1:ℕ):ℝ) • w‖ ≤ ‖(j:ℝ) • w + (0 + w)‖
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,zero_add]

variable {Z : ℕ → Ω → Mat k} {E : ℕ → ℝ}

/-- The comparison on the actual records does not require an ambient
filtration or a candidate stochastic solution. -/
def refinement_of_cross (he : Tendsto E atTop (𝓝 0))
    (hp : ∀ n m, n ≤ m → Paired ξ (Z m) (Z n) (E n)) :
    Refinement ξ Z where
  c := 0
  t := 1
  mesh := fun n => 1 / ((n:ℝ)+1)
  remainder := fun n => 2 * dim k * E n
  pos := le_rfl
  nn := fun _ => by positivity
  small := tendsto_one_div_add_atTop_nhds_zero_nat
  consistent := by simpa using he.const_mul (2 * dim k)
  compare := by
    intro n m h
    obtain ⟨x,hx,hu⟩ := (hp n m h).error
    exact ⟨x,hx,interpolate n hu⟩

theorem limit_of_cross (he : Tendsto E atTop (𝓝 0))
    (hp : ∀ n m, n ≤ m → Paired ξ (Z m) (Z n) (E n)) :
    ∃ K : Ω → Mat k, Sector.complete ξ K ∧ strong ξ Z K :=
  (refinement_of_cross he hp).limit (fun n => (hp n n le_rfl).left)

end Monitoring.Refine
