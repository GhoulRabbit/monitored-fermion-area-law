import SearchDiagonal
import SearchLine
import BondEulerWord

/-! The local charge used in the restarted search agrees, factor by
factor, with the amplified conditional matrix price. -/
noncomputable section
namespace Monitoring.Frontier
open Finset
variable {E V H : Type*} [DecidableEq E] [DecidableEq V] [Fintype E]
    {ends : E → Finset V} {v : V} {T : Finset H} {edge sig : H → Finset E}
    {mask : H → Finset V} {a h ν : ℝ} {p : H → ℝ}

def lineBlock (edge sig : H → Finset E) (h ν a : ℝ) (i : H) :=
  signedRate edge sig (adjusted (105/4) h ν a) (Real.exp (-a*(1/(2*a))))
    (21/20) (reduced (105/4)) i

omit [DecidableEq V] [Fintype E] in
theorem lineBlock_eq (i : H) {l : List E} (hl : l.Nodup) (ht : edge i = l.toFinset)
    (hn : edge i ≠ ∅) :
    lineBlock edge sig h ν a i =
      (21/20) * ((21/20)^l.length * Bond.polyCost (sig i) l (reduced (105/4))
        (Bond.fullRate l (reduced (105/4)) h ν (1/(2*a)))) := by
  rw [lineBlock,signedRate,if_neg hn,ht,List.toFinset_card_of_nodup hl,
    Bond.polyCost,Bond.fullRate,Real.exp_nat_mul,adjusted,mul_pow]
  ring

theorem Signed.line (hs : Signed ends v T edge sig mask)
    (h₂ : ∀ e, (ends e).card ≤ 2) (hdg : ∀ x, (incident ends x).card ≤ 2)
    (hh : 0 ≤ h) (hn : 0 ≤ ν) (ha : 0 < a)
    (h₁ : (105/2)*h+(11025/8)*ν ≤ a)
    (hp : ∀ i ∈ T, p i ≤ lineBlock edge sig h ν a i) :
    (Fixed v T edge sig mask → ∑ i ∈ T, p i < 1) ∧
      ((∀ i ∈ T, edge i ≠ ∅) → ∑ i ∈ T, p i ≤ 1449/2000) := by
  obtain ⟨hr,_,hy,hl⟩ := adjusted_chain hh hn ha h₁
  have hz : 0 < adjusted (105/4) h ν a := by unfold adjusted; positivity
  constructor
  · intro hf
    exact (hs.entry_line h₂ hdg hr hz.le (by norm_num : (0:ℝ) ≤ 21/20)
      (Real.exp_pos _).le hy hl.le hf hp).trans_lt (new_discount ha)
  intro he
  refine (hs.at_low (m:=2) h₂ hdg hr hz.le (by norm_num : (0:ℝ) ≤ 21/20)
    hy hl.le he (.inl rfl) hp).trans ?_
  norm_num

end Monitoring.Frontier