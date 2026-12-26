import RefineWiener

/-! # Pulse order on a nested pair of meshes -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}
open scoped Classical

def order (J : Type) [Fintype J] := (univ : Finset J).toList
def reverseTimes (m : ℕ) := (List.finRange m).reverse
def fineOrder (J : Type) [Fintype J] (m : ℕ) :=
  (reverseTimes m).product (order J)
def coarseOrder (J : Type) [Fintype J] (m : ℕ) :=
  ((order J).product (reverseTimes m)).map Prod.swap

theorem order_nodup (J : Type) [Fintype J] : (order J).Nodup := nodup_toList _

theorem time_nodup (m : ℕ) : (reverseTimes m).Nodup :=
  List.nodup_reverse.mpr (List.nodup_finRange m)

theorem fine_nodup (J : Type) [Fintype J] (m : ℕ) : (fineOrder J m).Nodup :=
  (time_nodup m).product (order_nodup J)

theorem order_perm (J : Type) [Fintype J] (m : ℕ) :
    (fineOrder J m).Perm (coarseOrder J m) := by
  have hj : (coarseOrder J m).Nodup :=
    ((order_nodup J).product (time_nodup m)).map (fun _ _ h => by
      simpa only [Prod.swap_swap] using congrArg Prod.swap h)
  refine (List.perm_ext_iff_of_nodup (fine_nodup J m) hj).mpr ?_
  rintro ⟨i,j⟩
  simp [fineOrder,coarseOrder,List.mem_product,order,reverseTimes,List.mem_finRange]

theorem cost_all {A : Type*} [Fintype A] (l : List A) (hn : l.Nodup)
    (h : ∀ i, i ∈ l) (b : A → ℝ) : cost b l = ∑ i, b i := by
  have he : l.toFinset = univ := by ext i; simp [h i]
  rw [cost,← List.sum_toFinset b hn,he]

theorem cost_times (m : ℕ) (t : ℕ → ℝ) (n : ℕ) :
    cost (fun i => intervalLength t (n+i.val)) (reverseTimes m) = t (n+m) - t n := by
  rw [cost_all _ (time_nodup m) (fun i => by simp [reverseTimes,List.mem_finRange]),
    Fin.sum_univ_eq_sum_range (fun i => intervalLength t (n+i)) m]
  simpa only [intervalLength,add_assoc,add_zero] using
    sum_range_sub (fun i => t (n+i)) m

theorem cost_fine (b : Fin m × J → ℝ) : cost b (fineOrder J m) = ∑ i, ∑ j, b (i,j) := by
  rw [cost_all _ (fine_nodup J m) ?_,Fintype.sum_prod_type]
  rintro ⟨i,j⟩
  simp [fineOrder,List.mem_product,order,reverseTimes,List.mem_finRange]

omit [MeasurableSpace Ω] in
theorem word_map {A B : Type*} (F : B → Ω → Mat k) (g : A → B) (l : List A) :
    word F (l.map g) = word (fun a => F (g a)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,word,ih]

omit [MeasurableSpace Ω] in
theorem word_product {A B : Type*} (F : A × B → Ω → Mat k) (l : List A) (r : List B) :
    word F (l ×ˢ r) = word (fun a => word (fun b => F (a,b)) r) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.product_cons,word_append,word_map,ih]
    rfl

end Monitoring.Refine
