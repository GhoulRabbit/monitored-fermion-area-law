import RefineReorder

/-!
# Arbitrary permutations in a coupled cell

Each pulse is used once on each path and the order can be unrelated.
There is no commutation condition, no uniform bound on the records and
no restriction on the number of factors.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open scoped Classical
variable {I : Type*} {F : I → Ω → Mat k} {b : I → ℝ}

/-- Refreshing exactly the listed coordinates preserves the law. -/
def independent (ξ : Measure Ω) (F : I → Ω → Mat k) : Prop :=
  ∀ l : List I, ∃ f : Ω × Ω → Ω, MeasurePreserving f (ξ.prod ξ) ξ ∧
    (∀ i ∈ l, ∀ p, F i (f p) = F i p.2) ∧ (∀ i ∉ l, ∀ p, F i (f p) = F i p.1)

def word (F : I → Ω → Mat k) : List I → Ω → Mat k
  | [] => fun _ => 1
  | i::l => fun ω => F i ω * word F l ω

def cost (b : I → ℝ) (l : List I) := (l.map b).sum

omit [MeasurableSpace Ω] in
theorem word_append (F : I → Ω → Mat k) (l r : List I) :
    word F (l++r) = fun ω => word F l ω * word F r ω := by
  induction l with
  | nil => simp [word]
  | cons i l ih => simp only [List.cons_append,word,ih,Matrix.mul_assoc]

omit [MeasurableSpace Ω] in
theorem word_congr {u v : Ω} {l : List I} (h : ∀ i ∈ l, F i u = F i v) :
    word F l u = word F l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F i u * word F l u = F i v * word F l v
    rw [h i (by simp),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem cost_nonneg (hb : ∀ i, 0 ≤ b i) (l : List I) : 0 ≤ cost b l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    change 0 ≤ b i + cost b l
    exact add_nonneg (hb i) ih

variable [IsProbabilityMeasure ξ]

theorem word_near (hi : independent ξ F) (h : ∀ i, Near ξ (F i) (b i))
    {l : List I} (hn : l.Nodup) : Near ξ (word F l) (dim k ^ 2 * cost b l) := by
  induction l with
  | nil =>
    simpa only [word,cost,List.map_nil,List.sum_nil,mul_zero] using
      (paired_self (one_complete (k:=k) ξ))
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨f,hf,hf',hf''⟩ := hi [i]
    have he (p : Ω × Ω) : word F l (f p) = word F l p.1 := by
      apply word_congr
      intro j hj
      exact hf'' j (by simpa using (show j ≠ i from fun he => hne (he ▸ hj))) p
    have hp := (ih hl).refresh (h i) hf (fun _ => rfl) he
      (fun _ => rfl) (hf' i (by simp))
    change Near ξ (fun ω => F i ω * word F l ω) (dim k ^ 2 * (b i + cost b l))
    rw [mul_add,add_comm]
    simpa only [one_mul] using hp

set_option maxHeartbeats 650000 in
theorem permutation (hi : independent ξ F) (h : ∀ i, Near ξ (F i) (b i))
    (hb : ∀ i, 0 ≤ b i) {l r : List I} (hn : l.Nodup) (hp : l.Perm r) :
    Paired ξ (word F l) (word F r) (shuffleCost k (cost b l)) := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := hp.symm.eq_nil
    subst r
    simpa [word,shuffleCost,cost] using (paired_self (one_complete (k:=k) ξ))
  | cons i l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨a,z,rfl⟩ := List.append_of_mem (hp.mem_iff.mp (show i ∈ i::l by simp))
    have hp' : l.Perm (a++z) := (hp.trans List.perm_middle).cons_inv
    have hnd := hp'.nodup_iff.mp hl
    obtain ⟨ha,hz,hd⟩ := List.nodup_append.mp hnd
    have hid : i ∉ a++z := fun he => hne (hp'.mem_iff.mpr he)
    have hia : i ∉ a := fun hi => hid (List.mem_append_left _ hi)
    have hiz : i ∉ z := fun hi => hid (List.mem_append_right _ hi)
    obtain ⟨f,hf,hf',hf''⟩ := hi [i]
    have hrest (w : List I) (hw : i ∉ w) (p : Ω × Ω) :
        word F w (f p) = word F w p.1 := by
      apply word_congr
      intro j hj
      exact hf'' j (by simpa using (show j ≠ i from fun he => hw (he ▸ hj))) p
    obtain ⟨g,hg,hg',hg''⟩ := hi z
    have hga (p : Ω × Ω) : word F a (g p) = word F a p.1 :=
      word_congr fun j hj => hg'' j (hd hj) p
    have hgz (p : Ω × Ω) : word F z (g p) = word F z p.2 :=
      word_congr fun j hj => hg' j hj p
    have hc : cost b a ≤ cost b l := by
      unfold cost
      rw [(hp'.map b).sum_eq,List.map_append,List.sum_append]
      exact le_add_of_nonneg_right (cost_nonneg hb z)
    have hh := (word_near hi h ha).mono (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    have hx := ih hl hp'
    rw [word_append] at hx
    rw [word_append,word,word]
    exact hx.insert (word_near hi h hl) hh (word_near hi h hz).right (h i)
      hg hga hgz hf (hrest l hne) (hrest z hiz) (hrest a hia) (hf' i (by simp))

end Monitoring.Refine
