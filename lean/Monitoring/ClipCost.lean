import Monitoring.ClipBand

/-! Variational formula for a cap on each singular value. We only
need projections on the output space of the rectangular matrix. -/
noncomputable section
namespace Monitoring.Clip
open Matrix Finset
open scoped ComplexOrder
variable {D J : Type*} [Fintype D] [Fintype J] [DecidableEq D]
  {P Q : Matrix D D ℂ}

theorem project.contract (hp : project P) {W : Matrix D J ℂ} (hw : leftContraction W) :
    leftContraction (P * W) := by
  have h := hp.compl.pos.add (PosSemidef.mul_mul_conjTranspose_same hw P)
  rw [hp.1,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hp.2,
      ← add_sub_assoc,sub_add_cancel] at h
  unfold leftContraction
  rw [conjTranspose_mul,hp.1]
  simpa only [Matrix.mul_assoc] using h

theorem project.erase (hp : project P) (M : Matrix D J ℂ) :
    schmidtSum (P * M) ≤ schmidtSum M := by
  obtain ⟨W,hw,_,he⟩ := polar_witness (P * M)
  have h := schmidt_dual M (hp.contract hw)
  rw [conjTranspose_mul,hp.1,← Matrix.mul_assoc,trace_mul_cycle,he] at h
  exact h

theorem project_further (hq : project Q) (he : Q * P = P)
    (M : Matrix D J ℂ) :
    schmidtSum ((1-Q) * M) ≤ schmidtSum ((1-P) * M) := by
  have e := hq.compl.erase ((1-P) * M)
  rw [← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul (1 : Matrix D D ℂ) Q P,
      Matrix.one_mul,he,sub_self,sub_zero] at e
  exact e

theorem cap_le (M : Matrix D J ℂ) (t : ℝ) (hp : project P) :
    capped t M ≤ schmidtSum ((1-P) * M) + t * P.trace.re := by
  let W := band M (fun i => min (singular M i) t)
  have hl : (leftRoot M - W).PosSemidef := by
    rw [← band_root]
    exact band_mono M (fun _ => min_le_left _ _)
  have hr : ((t : ℂ) • (1 : Matrix D D ℂ) - W).PosSemidef := by
    rw [← band_const M]
    exact band_mono M (fun _ => min_le_right _ _)
  have h := positive_trace_mul hp.compl.pos hl
  have g := positive_trace_mul hp.pos hr
  rw [Matrix.mul_sub,Matrix.sub_mul _ _ W, Matrix.one_mul,trace_sub,trace_sub,
      Complex.sub_re,Complex.sub_re] at h
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at g
  obtain ⟨U,hu,_,he⟩ := polar_witness M
  have z := schmidt_dual ((1-P)*M) hu
  rw [Matrix.mul_assoc,he] at z
  have ec : W.trace.re = capped t M := band_trace M _
  linarith only [h,g,z,ec]

theorem root_project (M : Matrix D J ℂ) (hp : project P)
    (h : (P * leftRoot M).PosSemidef) :
    leftRoot (P * M) = P * leftRoot M := by
  symm
  apply h.eq_sqrt_of_sq_eq (posSemidef_self_mul_conjTranspose _)
  have e := h.1.eq
  rw [conjTranspose_mul,(leftRoot_psd M).1.eq,hp.1] at e
  rw [pow_two,← e,conjTranspose_mul,hp.1]
  calc
    _ = P * (leftRoot M * leftRoot M) * P := by
      conv_lhs => lhs; rw [e]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [leftRoot_sq]; simp only [Matrix.mul_assoc]

theorem cap_attained (M : Matrix D J ℂ) (t : ℝ) :
    ∃ P : Matrix D D ℂ, project P ∧
      capped t M = schmidtSum ((1-P) * M) + t * P.trace.re := by
  have hp := band_high M t
  let y := fun i => (1-high M t i) * singular M i
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    unfold y high
    split
    · simp
    · simpa using singular_nn M i
  have eq : (1-band M (high M t)) * leftRoot M = band M y := by
    rw [band_low,← band_root,band_mul]
  refine ⟨_,hp,?_⟩
  unfold schmidtSum
  rw [root_project M hp.compl (by rw [eq]; exact band_pos M hy),eq,band_trace,band_trace,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold y high
  by_cases hh : t < singular M i
  · simp [hh,min_eq_right hh.le]
  · simp [hh,min_eq_left (not_lt.mp hh)]

theorem cap_add (M N : Matrix D J ℂ) {t : ℝ} (ht : 0 ≤ t) :
    capped t (M+N) ≤ capped t M + capped t N := by
  obtain ⟨P,hp,ep⟩ := cap_attained M t
  obtain ⟨Q,hq,eq⟩ := cap_attained N t
  obtain ⟨Z,hz,zp,zq,tz⟩ := projection_union hp hq
  have h := cap_le (M+N) t hz
  rw [Matrix.mul_add] at h
  rw [ep,eq]
  linarith only [h,schmidt_add ((1-Z)*M) ((1-Z)*N),
    project_further hz zp M,project_further hz zq N,mul_le_mul_of_nonneg_left tz ht]

end Monitoring.Clip
