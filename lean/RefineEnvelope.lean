import RefineLayers

/-! # Recovering a uniform tail bound from all diagonal comparisons -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

variable {Z : ℕ → Ω → Mat k}

theorem uniform_upper {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : ∀ n m, n ≤ m → u n m ≤ C)
    (h : ∀ f : ℕ → ℕ, (∀ n, n ≤ f n) → Tendsto (fun n => u n (f n)) atTop (𝓝 0)) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ n m, n ≤ m → u n m ≤ E n := by
  have he (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ ∀ l ≥ n, u n l ≤ u n m + 1/((n:ℝ)+1) := by
    let S := u n '' Set.Ici n
    have hs : S.Nonempty := ⟨u n n,n,Set.mem_Ici.mpr le_rfl,rfl⟩
    have hd : BddAbove S := by
      refine ⟨C,?_⟩
      rintro _ ⟨l,hl,rfl⟩
      exact hb n l hl
    have hp : sSup S - 1/((n:ℝ)+1) < sSup S := sub_lt_self _ (by positivity)
    obtain ⟨_,⟨m,hm,rfl⟩,hy⟩ := exists_lt_of_lt_csSup hs hp
    refine ⟨m,hm,fun l hl => ?_⟩
    have hh := le_csSup hd (show u n l ∈ S from ⟨l,hl,rfl⟩)
    linarith only [hh,hy]
  choose f hf hbound using he
  exact ⟨fun n => u n (f n) + 1/((n:ℝ)+1),by simpa using (h f hf).add tendsto_one_div_add_atTop_nhds_zero_nat,
    fun n m hnm => hbound n m hnm⟩

theorem cross_norm (hk : Sector.complete ξ K) (hl : Sector.complete ξ L) (i j : Occ k) :
    ‖cross ξ K L i j‖ ≤ dim k := by
  rw [(cross_entries (entries_L2 hk) (entries_L2 hl) i j).2]
  calc
    _ ≤ ∑ _ : Occ k, (1 : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [← (toL2_inner (entries_L2 hk r i) (entries_L2 hl r j)).2]
      exact cross_weight_le_one hk hl r r i j
    _ = dim k := by simp [dim]

def distance (ξ : Measure Ω) (Z : ℕ → Ω → Mat k) (n m : ℕ) :=
  ∑ i, ∑ j, ‖cross ξ (Z m) (Z n) i j - (1 : Mat k) i j‖

theorem compared_of_diagonals (hc : ∀ n, Sector.complete ξ (Z n))
    (h : ∀ (f : ℕ → ℕ), (∀ n, n ≤ f n) → ∀ i j,
      Tendsto (fun n => cross ξ (Z (f n)) (Z n) i j) atTop (𝓝 ((1 : Mat k) i j))) :
    Compared ξ Z := by
  have hb (n m : ℕ) (_ : n ≤ m) :
      distance ξ Z n m ≤ ∑ _ : Occ k, ∑ _ : Occ k, (dim k + 1) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact (norm_sub_le _ _).trans (add_le_add (cross_norm (hc m) (hc n) i j) (one_norm i j))
  have hd (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
      Tendsto (fun n => distance ξ Z n (f n)) atTop (𝓝 0) := by
    have hs (i j : Occ k) : Tendsto
        (fun n => ‖cross ξ (Z (f n)) (Z n) i j - (1 : Mat k) i j‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (h f hf i j)
    simpa [distance] using tendsto_finset_sum univ fun i _ =>
      tendsto_finset_sum univ (fun j _ => hs i j)
  obtain ⟨E,he,hE⟩ := uniform_upper hb hd
  refine ⟨E,he,fun n m hnm => ⟨hc m,hc n,fun i j => ?_⟩⟩
  apply le_trans _ (hE n m hnm)
  exact (single_le_sum (f:=fun r => ‖cross ξ (Z m) (Z n) i r - (1 : Mat k) i r‖)
    (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun s => ∑ r, ‖cross ξ (Z m) (Z n) s r - (1 : Mat k) s r‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))

end Monitoring.Refine
