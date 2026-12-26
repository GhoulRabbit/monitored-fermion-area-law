import SearchProfile
import SearchSharp

noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge sig : H → Finset E}
    {mask : H → Finset V} {Δ : ℕ} {A R z d r : ℝ} {p : H → ℝ}

theorem Signed.entry (h : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hd : ∀ x, (incident ends x).card ≤ Δ)
    (hr : 1 < R) (hz : 0 ≤ z) (hu : 0 ≤ r) (hd' : 0 ≤ d)
    (ha : 1 ≤ A) (hl : (1+((2*z)/(R-1))*A)^Δ ≤ A)
    (hf : Fixed v T edge sig mask)
    (hp : ∀ i ∈ T, p i ≤ signedRate edge sig z d r R i) :
    ∑ i ∈ T, p i ≤ r * (d+(A-1)) := by
  let S := T.filter (fun i => edge i = ∅)
  let U := T.filter (fun i => ¬edge i = ∅)
  have hs : S ⊆ T := filter_subset _ _
  have hu' : U ⊆ T := filter_subset _ _
  have hs' : ∀ i ∈ S, edge i = ∅ := fun _ hi => (mem_filter.mp hi).2
  have he : ∀ i ∈ S, sig i = ∅ := by
    intro i hi
    have hh := h.support i (hs hi)
    rw [hs' i hi] at hh
    exact subset_empty.mp hh
  have hc := ((h.restrict hs).count h₂ hs' he).2 (hf.restrict hs)
  simp only [card_empty,pow_zero] at hc
  have hh := (h.restrict hu').horizontal (m:=1) h₂ hd hr hz hu ha hl
    (fun _ hi => (mem_filter.mp hi).2) (.inr ⟨rfl,hf.restrict hu'⟩) (fun i hi => hp i (hu' hi))
  rw [Nat.cast_one,one_mul] at hh
  rw [← sum_filter_add_sum_filter_not T (fun i => edge i = ∅),mul_add]
  refine add_le_add ?_ hh
  calc
    _ ≤ ∑ _i ∈ S, r*d := sum_le_sum fun i hi => by
      simpa only [signedRate,hs' i hi,if_true] using hp i (hs hi)
    _ ≤ r*d := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg hu hd') (by exact_mod_cast hc)

def charge (Δ : ℕ) (h ν a : ℝ) :=
  (21/20) * Real.exp ((2*(16*Δ)*h+2*(16*Δ)^2*ν)*(1/(2*a)))

def whiteBlock (edge sig : H → Finset E) (Δ : ℕ) (h ν a : ℝ) (i : H) :=
  signedRate edge sig (charge Δ h ν a) (Real.exp (-a*(1/(2*a)))) (21/20) (16*Δ) i

variable {a h ν : ℝ}

theorem charge_step (hd : 1 ≤ Δ) (ha : 0 < a)
    (h₁ : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a) :
    (1+((2*charge Δ h ν a)/(16*Δ-1))*(269/200))^Δ ≤ (269/200:ℝ) := by
  have he : (2*charge Δ h ν a)/(16*Δ-1) =
      2*(21/20)*Monitoring.price (16*Δ) h ν (1/(2*a)) := by
    unfold charge Monitoring.price
    ring
  rw [he]
  exact (sharp_parameters hd ha h₁).2

theorem Signed.sharp (hs : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hdg : ∀ x, (incident ends x).card ≤ Δ)
    (hd : 1 ≤ Δ) (ha : 0 < a)
    (h₁ : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a)
    (hp : ∀ i ∈ T, p i ≤ whiteBlock edge sig Δ h ν a i) :
    (Fixed v T edge sig mask → ∑ i ∈ T, p i < 1) ∧
      ((∀ i ∈ T, edge i ≠ ∅) → ∑ i ∈ T, p i ≤ 1449/2000) := by
  have hr : 1 < 16*(Δ:ℝ) := by
    have hh : 1 ≤ (Δ:ℝ) := by exact_mod_cast hd
    linarith
  have hz : 0 ≤ charge Δ h ν a := by unfold charge; positivity
  have hl := charge_step hd ha h₁
  constructor
  · intro hf
    exact (hs.entry h₂ hdg hr hz (by norm_num : (0:ℝ) ≤ 21/20)
      (Real.exp_pos _).le (by norm_num) hl hf hp).trans_lt (new_discount ha)
  intro he
  refine (hs.horizontal (m:=2) h₂ hdg hr hz (by norm_num : (0:ℝ) ≤ 21/20)
    (by norm_num) hl he (.inl rfl) hp).trans ?_
  norm_num

end Monitoring.Frontier