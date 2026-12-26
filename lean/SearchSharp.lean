import SearchRates

/-! Explicit improved constants after resolving the parity of every
bond. A prescribed vertical leg leaves at most 2^k choices. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {h ν a : ℝ} {Δ : ℕ}

theorem sharp_parameters (hd : 1 ≤ Δ) (ha : 0 < a)
    (h₁ : 32*(Δ:ℝ)*h + 512*(Δ:ℝ)^2*ν ≤ a) :
    let y := 2*(21/20)*Monitoring.price (16*Δ) h ν (1/(2*a))
    0 < y ∧ (1+y*(269/200)) ^ Δ ≤ 269/200 := by
  let y := 2*(21/20)*Monitoring.price (16*Δ) h ν (1/(2*a))
  have hd1 : 1 ≤ (Δ:ℝ) := by exact_mod_cast hd
  have hr : 1 < 16*(Δ:ℝ) := by linarith
  have hden := sub_pos.mpr hr
  have hp : 0 < y := by unfold y Monitoring.price; positivity
  have hq := half_price (R:=16*Δ) (h:=h) (ν:=ν) ha hr (by linarith)
  have hl : y * (16*(Δ:ℝ)-1) < 693/200 := by
    rw [lt_div_iff₀ hden] at hq
    unfold y
    linarith
  refine ⟨hp,?_⟩
  change (1+y*(269/200)) ^ Δ ≤ (269/200:ℝ)
  by_cases hh : 4 ≤ Δ
  · have h4 : 4 ≤ (Δ:ℝ) := by exact_mod_cast hh
    apply small_step hp.le
    linarith [mul_le_mul_of_nonneg_left h4 hp.le]
  have hs : Δ ≤ 3 := by omega
  have hh' : (1+y*(269/200)) ^ Δ ≤
      (1+(693/200)/(16*(Δ:ℝ)-1)*(269/200)) ^ Δ := by
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hden).mpr hl).le (by norm_num))) Δ
  refine hh'.trans ?_
  interval_cases Δ <;> norm_num

theorem sharp_chain (ha : 0 < a) (h₁ : (105/2)*h + (11025/8)*ν ≤ a) (N : ℕ) :
    let y := 2*(21/20)*Monitoring.price (105/4) h ν (1/(2*a))
    0 < y ∧ y < 1 ∧ 1/(1-y)^2 < 269/200 ∧
      (21/20)*(Real.exp (-a*(1/(2*a))) +
        (∑ k ∈ range (N+1), ((k:ℝ)+1)*y^k)-1) < 1 := by
  let y := 2*(21/20)*Monitoring.price (105/4) h ν (1/(2*a))
  have hp : 0 < y := by unfold y Monitoring.price; positivity
  have hq := half_price (R:=105/4) (h:=h) (ν:=ν) ha (by norm_num) (by linarith)
  have hm : y < 11/80 := by unfold y; linarith
  have hu : y < 1 := by linarith
  have hb : 1/(1-y)^2 < (269/200:ℝ) := by
    have hd : (69/80:ℝ)^2 < (1-y)^2 := by
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (by linarith : 0 < (1-y)^2)]
    linarith
  refine ⟨hp,hu,hb,?_⟩
  have ht := (chain_tail (N+1) hp.le hu).trans hb.le
  change (21/20)*(Real.exp (-a*(1/(2*a))) +
        (∑ k ∈ range (N+1), ((k:ℝ)+1)*y^k)-1) < 1
  linarith [new_discount ha]

end Monitoring.Frontier