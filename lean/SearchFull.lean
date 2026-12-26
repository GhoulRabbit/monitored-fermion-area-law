import SearchDiagonal
import BondEulerWord

/-! The local charge used in the restarted search agrees, factor by
factor, with the amplified conditional matrix price. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge sig : H → Finset E}
    {mask : H → Finset V} {Δ : ℕ} {a h ν : ℝ} {p : H → ℝ}

def fullBlock (edge sig : H → Finset E) (Δ : ℕ) (h ν a : ℝ) (i : H) :=
  signedRate edge sig (adjusted (16*Δ) h ν a) (Real.exp (-a*(1/(2*a))))
    (21/20) (reduced (16*Δ)) i

omit [DecidableEq V] [Fintype E] in
theorem fullBlock_eq (i : H) {l : List E} (hl : l.Nodup) (ht : edge i = l.toFinset)
    (hn : edge i ≠ ∅) :
    fullBlock edge sig Δ h ν a i =
      (21/20) * ((21/20)^l.length * Bond.polyCost (sig i) l (reduced (16*Δ))
        (Bond.fullRate l (reduced (16*Δ)) h ν (1/(2*a)))) := by
  rw [fullBlock,signedRate,if_neg hn,ht,List.toFinset_card_of_nodup hl,
    Bond.polyCost,Bond.fullRate,Real.exp_nat_mul,adjusted,mul_pow]
  ring

theorem Signed.full (hs : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hdg : ∀ x, (incident ends x).card ≤ Δ)
    (hd : 1 ≤ Δ) (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a)
    (h₁ : 32*(Δ:ℝ)*h+512*(Δ:ℝ)^2*ν ≤ a)
    (hp : ∀ i ∈ T, p i ≤ fullBlock edge sig Δ h ν a i) :
    (Fixed v T edge sig mask → ∑ i ∈ T, p i < 1) ∧
      ((∀ i ∈ T, edge i ≠ ∅) → ∑ i ∈ T, p i ≤ 1449/2000) := by
  obtain ⟨hr,hz,hl⟩ := adjusted_graph hd hh hn ha h₁
  constructor
  · intro hf
    exact (hs.entry h₂ hdg hr hz.le (by norm_num : (0:ℝ) ≤ 21/20)
      (Real.exp_pos _).le (by norm_num) hl hf hp).trans_lt (new_discount ha)
  intro he
  refine (hs.horizontal (m:=2) h₂ hdg hr hz.le (by norm_num : (0:ℝ) ≤ 21/20)
    (by norm_num) hl he (.inl rfl) hp).trans ?_
  norm_num

end Monitoring.Frontier