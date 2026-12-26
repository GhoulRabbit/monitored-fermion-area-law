import SearchPorts

/-! A geometric bound for one connected component. Adding a new
block across a pending port costs its own horizontal diameter, and
in time it can advance by at most one slab. -/
namespace Monitoring.Search.Ports
open Finset
variable {H P : Type*} [DecidableEq H] [DecidableEq P]
    {A : Ports H P} {t : Finset H} {a : H} {L : ℕ}

theorem Complete.distance (ht : A.Complete t) (ha : a ∈ t) (k : H → ℕ)
    (seen : H → ℕ → Prop) (init : ∀ j, seen a j → j ≤ L+k a)
    (step : ∀ x ∈ t, ∀ y ∈ t, ∀ p ∈ A.asks x, p ∈ A.gives y →
      ∀ j, seen y j → ∃ i, seen x i ∧ j ≤ i+k y) :
    ∀ b ∈ t, ∀ j, seen b j → j ≤ L+∑ x ∈ t, k x := by
  classical
  let good := fun u : Finset H =>
    a ∈ u ∧ ∀ b ∈ u, ∀ j, seen b j → j ≤ L+∑ x ∈ u, k x
  have hn : (t.powerset.filter good).Nonempty := by
    refine ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),?_,?_⟩⟩
    · exact mem_singleton_self _
    intro b hb j hj
    obtain rfl := mem_singleton.mp hb
    simpa using init j hj
  obtain ⟨u,hu,hmax⟩ := exists_max_image _ Finset.card hn
  obtain ⟨hs,ha',hg⟩ := mem_filter.mp hu
  have hs' := mem_powerset.mp hs
  have e : u = t := by
    by_contra h
    obtain ⟨x,hx,y,hy,p,hp,hq⟩ := ht.connected u (Finset.ssubset_iff_subset_ne.mpr ⟨hs',h⟩) ⟨a,ha'⟩
    obtain ⟨hy,hny⟩ := mem_sdiff.mp hy
    have hw : insert y u ∈ t.powerset.filter good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hs'),mem_insert_of_mem ha',?_⟩
      intro b hb j hj
      rw [sum_insert hny]
      rcases mem_insert.mp hb with rfl|hb
      · obtain ⟨i,hi,he⟩ := step x (hs' hx) _ hy p hp hq j hj
        have hh := hg x hx i hi
        omega
      have hh := hg b hb j hj
      omega
    have hh := hmax _ hw
    rw [card_insert_of_not_mem hny] at hh
    omega
  rw [← e]
  exact hg

structure Geometry (A : Ports H P) (t : Finset H) (k : H → ℕ)
    (s : H → Finset ℕ) (level : H → ℕ) : Prop where
  span : ∀ x ∈ t, ∀ i ∈ s x, ∀ j ∈ s x, j ≤ i+k x
  link : ∀ x ∈ t, ∀ y ∈ t, ∀ p ∈ A.asks x, p ∈ A.gives y →
    (∃ i ∈ s x, i ∈ s y) ∧ level y ≤ level x+1

variable {k : H → ℕ} {s : H → Finset ℕ} {level : H → ℕ} {m M : ℕ}

theorem Geometry.space (g : Geometry A t k s level) (ht : A.Complete t)
    (ha : a ∈ t) (hs : L ∈ s a) (h : ∃ b ∈ t, ∃ j ∈ s b, m ≤ j) :
    m-L ≤ ∑ x ∈ t, k x := by
  obtain ⟨b,hb,j,hj,hle⟩ := h
  have hh := ht.distance ha k (fun x j => j ∈ s x) (g.span a ha L hs)
    (fun x hx y hy p hp hq i hi => by
      obtain ⟨c,hc,hd⟩ := (g.link x hx y hy p hp hq).1
      exact ⟨c,hc,g.span y hy c hd i hi⟩) b hb j hj
  omega

theorem Geometry.time (g : Geometry A t k s level) (ht : A.Complete t)
    (ha : a ∈ t) (hs : level a ≤ 1) (h : ∃ b ∈ t, M ≤ level b) :
    M ≤ t.card := by
  obtain ⟨b,hb,hle⟩ := h
  have hh := ht.distance (L:=0) ha (fun _ => 1) (fun x i => i = level x)
    (fun _ he => he.trans_le hs)
    (fun x hx y hy p hp hq i he => ⟨level x,rfl,he.trans_le (g.link x hx y hy p hp hq).2⟩)
    b hb (level b) rfl
  simpa using hle.trans hh

end Monitoring.Search.Ports