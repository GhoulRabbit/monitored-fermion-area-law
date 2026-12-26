import SearchHalf
import SearchWeighted

/-! A sufficient monitoring condition on every bounded-degree graph.
The spatial factor and the temporal discount are 21/20 and 20/21. -/
noncomputable section
namespace Monitoring.Frontier
open Real Finset
variable {h ν a : ℝ} {Δ : ℕ}

theorem graph_parameters (hd : 1 ≤ Δ) (ha : 0 < a)
    (h₁ : 64*(Δ:ℝ)*h + 2048*(Δ:ℝ)^2*ν ≤ a) :
    let y := 4*(21/20)*Monitoring.price (32*Δ) h ν (1/(2*a))
    0 < y ∧ (1+y*(269/200)) ^ Δ ≤ 269/200 := by
  let y := 4*(21/20)*Monitoring.price (32*Δ) h ν (1/(2*a))
  have hd1 : 1 ≤ (Δ:ℝ) := by exact_mod_cast hd
  have hr : 1 < 32*(Δ:ℝ) := by linarith
  have hden := sub_pos.mpr hr
  have hp : 0 < y := by unfold y Monitoring.price; positivity
  have hq := half_price (R:=32*Δ) (h:=h) (ν:=ν) ha hr (by linarith)
  have hl : y * (32*(Δ:ℝ)-1) < 693/100 := by
    rw [lt_div_iff₀ hden] at hq
    unfold y
    linarith
  refine ⟨hp,?_⟩
  change (1+y*(269/200)) ^ Δ ≤ (269/200:ℝ)
  rcases eq_or_lt_of_le hd with he | he
  · have d : (Δ:ℝ) = 1 := by exact_mod_cast he.symm
    rw [d] at hl
    rw [← he,pow_one]
    linarith
  have h2 : 2 ≤ (Δ:ℝ) := by exact_mod_cast Nat.succ_le_of_lt he
  apply small_step hp.le
  linarith [mul_le_mul_of_nonneg_left h2 hp.le]

theorem chain_parameters (ha : 0 < a) (h₁ : 104*h + 5408*ν ≤ a) (N : ℕ) :
    let y := 4*(21/20)*Monitoring.price 52 h ν (1/(2*a))
    0 < y ∧ y < 1 ∧
      (21/20)*(Real.exp (-a*(1/(2*a))) +
        (∑ k ∈ range (N+1), ((k:ℝ)+1)*y^k)-1) < 1 := by
  let y := 4*(21/20)*Monitoring.price 52 h ν (1/(2*a))
  have hp : 0 < y := by unfold y Monitoring.price; positivity
  have hq := half_price (R:=52) (h:=h) (ν:=ν) ha (by norm_num) (by linarith)
  have hm : y < 17/125 := by unfold y; linarith
  have hu : y < 1 := by linarith
  refine ⟨hp,hu,?_⟩
  have hb : 1/(1-y)^2 < (269/200:ℝ) := by
    have hd : (108/125:ℝ)^2 < (1-y)^2 := by
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (by linarith : 0 < (1-y)^2)]
    linarith
  have ht := (chain_tail (N+1) hp.le hu).trans hb.le
  change (21/20)*(Real.exp (-a*(1/(2*a))) +
        (∑ k ∈ range (N+1), ((k:ℝ)+1)*y^k)-1) < 1
  linarith [new_discount ha]

variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {T : Finset (Finset E)}

theorem graph_step (h2 : ∀ e, (ends e).card ≤ 2)
    (hdg : ∀ x, (incident ends x).card ≤ Δ)
    (hd : 1 ≤ Δ) (ha : 0 < a)
    (h₁ : 64*(Δ:ℝ)*h + 2048*(Δ:ℝ)^2*ν ≤ a)
    (hc : ∀ t ∈ T, Reached ends {v} t) (hne : ∅ ∉ T) :
    let y := 4*(21/20)*Monitoring.price (32*Δ) h ν (1/(2*a))
    (21/20) * (Real.exp (-a*(1/(2*a))) + ∑ t ∈ T, y^t.card) < 1 := by
  obtain ⟨hy,hl⟩ := graph_parameters hd ha h₁
  have hsum := weighted_nonempty h2 hdg hy.le (by norm_num) hl hc hne
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) (by norm_num))
    (new_discount ha)

end Monitoring.Frontier