import RowCatalog
import BondGateSymmetry
import BondCellFlow

/-! A component with one final odd endpoint traverses every time slice.
Only actual two-site bonds can enter a quadratic pulse. Deleting all
other incidences for the second use of the flip rule keeps this valid
for graphs presented with unused singleton or empty edge labels. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Matrix Frame Frontier
open scoped Classical
variable {I Ω : Type*} {k N : ℕ} {ends : I → Occ k}
    {U : ℕ → (I → ℂ) → Ω → Mat k}

def proper (ends : I → Occ k) (e : I) :=
  if (ends e).card = 2 then ends e else ∅

theorem proper_onGraph {i j : Mode k} {a : (I → ℂ) → ℂ} (h : onGraph ends i j a) :
    onGraph (proper ends) i j a := by
  rcases h with h | ⟨hn, e, he, hz⟩
  · exact Or.inl h
  refine Or.inr ⟨hn, e, ?_, hz⟩
  simp [proper, he, hn]

theorem proper_gates {F : (I → ℂ) → Ω → Mat k} (h : gates ends F) :
    gates (proper ends) F := by
  intro ω
  obtain ⟨w, hw, he⟩ := h ω
  refine ⟨w, ?_, he⟩
  intro f hf
  rcases hw f hf with hh | ⟨s, a, i, j, ha, eq⟩
  · exact Or.inl hh
  exact Or.inr ⟨s, a, i, j, fun t => proper_onGraph (ha t), eq⟩

def parity (s : Occ k) := (-1 : ℂ) ^ s.card

theorem parity_inter (D s : Occ k) :
    parity (D ∩ s) = ∏ x ∈ D, bit x s := by
  have he : D.filter (· ∈ s) = D ∩ s := by ext; simp
  simp only [bit, character, decide_eq_true_eq, ← prod_filter, he, prod_const, parity]

theorem incident_even {D : Occ k} {e : I} (b : Bool)
    (h : ∀ x ∈ D, x ∈ ends e → ends e ⊆ D) :
    (∏ x ∈ D, edgeSign (fun i => decide (x ∈ proper ends i)) e b) = 1 := by
  by_cases hc : (ends e).card = 2
  · by_cases hex : ∃ x ∈ D, x ∈ ends e
    · obtain ⟨x, hx, hx'⟩ := hex
      have hsub := h x hx hx'
      have he : D.filter (· ∈ ends e) = ends e := by
        ext y
        exact mem_filter.trans ⟨And.right, fun hy => ⟨hsub hy, hy⟩⟩
      simp only [edgeSign, proper, hc, if_true, decide_eq_true_eq, ← prod_filter, he, prod_const]
      cases b <;> norm_num [character, hc]
    apply prod_eq_one
    intro x hx
    have hn : x ∉ ends e := fun hm => hex ⟨x, hx, hm⟩
    simp [edgeSign, proper, hc, hn]
  apply prod_eq_one
  intro x _
  simp [edgeSign, proper, hc]

variable [DecidableEq I] [Fintype I] {A : ℕ → Finset I}
    {g : Tape k I N} {c : Key N k I}

theorem layer_even (h : balanced (proper ends) g) (hc : c ∈ marks ends univ g)
    (j : Fin (N+1)) : parity (c.2 j).2.1 = parity (c.2 j).2.2 := by
  let D := sites c.1 j.val
  let f := read N g j.val
  have he : (∏ x ∈ D, incidentSign (proper ends) x f.1.1 f.1.2) = 1 := by
    unfold incidentSign
    rw [prod_comm]
    apply prod_eq_one
    exact fun e he => incident_even _ (fun _ hx hi => layer_closed hc j he hx hi)
  rw [(layer_masks hc j).1, (layer_masks hc j).2, parity_inter, parity_inter]
  calc
    _ = ∏ x ∈ D, bit x f.2.2 * incidentSign (proper ends) x f.1.1 f.1.2 :=
      prod_congr rfl (fun x _ => (h j).1 x)
    _ = _ := by rw [prod_mul_distrib, he, mul_one]

private lemma constant_faces (f : Fin (N+1) → ℂ)
    (hs : ∀ i j : Fin (N+1), i.val + 1 = j.val → f i = f j) (i : Fin (N+1)) :
    f i = f (Fin.last N) := by
  have h (t : ℕ) : ∀ h : t < N+1, f ⟨t,h⟩ = f 0 := by
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      have ht' : t < N+1 := by omega
      exact (hs ⟨t,ht'⟩ ⟨t+1,ht⟩ rfl).symm.trans (ih ht')
  exact (h i.val i.isLt).trans (h N (Nat.lt_succ_self N)).symm

theorem singleton_reaches (hg : ∀ j, gates ends (U j))
    (hl : g ∈ (tape A U N).live) (hc : c ∈ marks ends univ g) {x : Fin k}
    (hx : tip c = {x}) (j : Fin (N+1)) : (c.2 j).2.2.Nonempty := by
  have hb := balanced_of_live (fun i => (proper_gates (hg i)).flip) hl
  have hj := tape_joined (tape_mem hl)
  have hm := layer_even hb hc
  have hs := constant_faces (fun i => parity (c.2 i).2.1)
    (fun u v ht => (congrArg parity (successive hj hc u v ht)).trans (hm v).symm) j
  have he : parity (c.2 j).2.2 = parity (tip c) := (hm j).symm.trans hs
  apply nonempty_iff_ne_empty.mpr
  intro hn
  rw [hn, hx] at he
  norm_num [parity] at he

end Monitoring.Bond.Row
