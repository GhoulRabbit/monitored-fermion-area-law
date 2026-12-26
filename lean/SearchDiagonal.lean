import SearchCharge

/-! A single small change of the Cauchy radius absorbs the diagonal
noise correction. The sufficient monitoring strengths stay unchanged. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {h ν a x : ℝ} {Δ : ℕ}

def reduced (x : ℝ) := x - 1/32
def adjusted (x h ν a : ℝ) := (21/20) *
  Real.exp ((2*reduced x*h+2*((reduced x)^2+1/4)*ν)*(1/(2*a)))

theorem adjusted_bound (hx : 16 ≤ x) (hh : 0 ≤ h) (hn : 0 ≤ ν)
    (ha : 0 < a) (hm : 2*x*h + 2*x^2*ν ≤ a) :
    1 < reduced x ∧ 0 < adjusted x h ν a ∧ 2 * adjusted x h ν a < 693/200 := by
  have hr : 1 < reduced x := by unfold reduced; linarith
  have h₂ : (reduced x)^2+1/4 ≤ x^2 := by unfold reduced; nlinarith
  have hb : (2*reduced x*h+2*((reduced x)^2+1/4)*ν)*(1/(2*a)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*a)]
    linarith [mul_le_mul_of_nonneg_right h₂ hn,
      mul_le_mul_of_nonneg_right (show reduced x ≤ x by unfold reduced; linarith) hh]
  refine ⟨hr,by unfold adjusted; positivity,?_⟩
  unfold adjusted
  linarith [(Real.exp_le_exp.mpr hb).trans_lt half_up]

theorem adjusted_graph (hd : 1 ≤ Δ) (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a)
    (h₁ : 32*(Δ:ℝ)*h + 512*(Δ:ℝ)^2*ν ≤ a) :
    let x := 16*(Δ:ℝ)
    1 < reduced x ∧ 0 < adjusted x h ν a ∧
    (1+((2*adjusted x h ν a)/(reduced x-1))*(269/200))^Δ ≤ (269/200:ℝ) := by
  let x := 16*(Δ:ℝ)
  have hd1 : 1 ≤ (Δ:ℝ) := by exact_mod_cast hd
  have hx : 16 ≤ x := by unfold x; linarith
  obtain ⟨hr,hp,hb⟩ := adjusted_bound hx hh hn ha (by unfold x; linarith)
  refine ⟨hr,hp,?_⟩
  let y := (2*adjusted x h ν a)/(reduced x-1)
  have hp' : 0 < y := div_pos (by positivity) (by linarith)
  have hy : y * (reduced x-1) < 693/200 := by
    unfold y
    rwa [div_mul_cancel₀ _ (by linarith)]
  change (1+y*(269/200)) ^ Δ ≤ (269/200:ℝ)
  by_cases he : 5 ≤ Δ
  · have h5 : 5 ≤ (Δ:ℝ) := by exact_mod_cast he
    apply small_step hp'.le
    unfold reduced x at hy
    linarith [mul_le_mul_of_nonneg_left h5 hp'.le]
  have hs : Δ ≤ 4 := by omega
  have hh' : (1+y*(269/200)) ^ Δ ≤
      (1+(693/200)/(reduced x-1)*(269/200)) ^ Δ := by
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by linarith : 0 < reduced x-1)).mpr hy).le
        (by norm_num))) Δ
  refine hh'.trans ?_
  unfold reduced x
  interval_cases Δ <;> norm_num

theorem adjusted_chain (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a)
    (h₁ : (105/2)*h + (11025/8)*ν ≤ a) :
    let x := (105/4:ℝ)
    let y := (2*adjusted x h ν a)/(reduced x-1)
    1 < reduced x ∧ 0 < y ∧ y < 1 ∧ 1/(1-y)^2 < 269/200 := by
  let x := (105/4:ℝ)
  let y := (2*adjusted x h ν a)/(reduced x-1)
  obtain ⟨hr,hp,hb⟩ := adjusted_bound (show 16 ≤ x by unfold x; norm_num)
    hh hn ha (by unfold x; linarith)
  have hy : 0 < y := div_pos (by positivity) (by linarith)
  have hm : y < 11/80 := by
    unfold y
    rw [div_lt_iff₀ (by linarith : 0 < reduced x-1)]
    rw [show reduced x-1 = 807/32 by unfold reduced x; norm_num]
    linarith
  have hd : (69/80:ℝ)^2 < (1-y)^2 := by
    exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  refine ⟨hr,hy,(show y < 1 by linarith),?_⟩
  change 1/(1-y)^2 < (269/200:ℝ)
  rw [div_lt_iff₀ (by linarith : 0 < (1-y)^2)]
  linarith

end Monitoring.Frontier