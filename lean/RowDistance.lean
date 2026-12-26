import RowCrossing

/-! An intrinsic distance certificate. A path records one horizontal
bond at each step. Its length is allowed to be zero, and no connectedness
assumption is imposed. Distances to the opposite side are capped at B. -/
noncomputable section
namespace Monitoring.Bond.Row
open Finset Frontier
open scoped Classical
variable {I : Type*} {k m n B t : ℕ}

inductive Path (ends : I → Occ k) (x : Fin k) : Fin k → ℕ → Prop
  | nil : Path ends x x 0
  | step {u : Fin k} {r : ℕ} (h : Path ends x u r)
      (e : I) (hu : u ∈ ends e) (v : Fin k) (hv : v ∈ ends e) : Path ends x v (r+1)

theorem Path.cost {ends : I → Occ k} {x y : Fin k} {f : Fin k → ℕ}
    (h : Path ends x y t) (hf : Nearest ends f) : f x ≤ f y + t := by
  induction h with
  | nil => exact le_rfl
  | step _ e hu v hv ih =>
    have hstep := hf e v hv _ hu
    omega

variable {ends : I → Occ (m+n)} {d : ℕ → ℕ}

/-- A route starts at any site on the right, with the cap as a fallback. -/
def route (m n : ℕ) (ends : I → Occ (m+n)) (B : ℕ) (v : Fin (m+n)) (t : ℕ) : Prop :=
  t = B ∨ ∃ j : Fin n, Path ends (j.natAdd m) v t

theorem route_exists (m n : ℕ) (ends : I → Occ (m+n)) (B : ℕ) (v : Fin (m+n)) :
    ∃ t, route m n ends B v t := ⟨B, Or.inl rfl⟩

def distance (m n : ℕ) (ends : I → Occ (m+n)) (B : ℕ) (v : Fin (m+n)) :=
  Nat.find (route_exists m n ends B v)

theorem distance_spec (v : Fin (m+n)) :
    route m n ends B v (distance m n ends B v) :=
  Nat.find_spec (route_exists m n ends B v)

theorem distance_min {v : Fin (m+n)} (h : route m n ends B v t) :
    distance m n ends B v ≤ t := Nat.find_min' (route_exists m n ends B v) h

theorem distance_le (v : Fin (m+n)) : distance m n ends B v ≤ B :=
  distance_min (Or.inl rfl)

theorem distance_right (j : Fin n) : distance m n ends B (j.natAdd m) = 0 :=
  Nat.eq_zero_of_le_zero (distance_min (Or.inr ⟨j, Path.nil⟩))

theorem distance_nearest : Nearest ends (distance m n ends B) := by
  intro e u hu v hv
  rcases distance_spec (ends:=ends) (B:=B) u with h | ⟨j, hj⟩
  · rw [h]
    exact (distance_le _).trans (Nat.le_succ _)
  exact distance_min (Or.inr ⟨j, hj.step e hu v hv⟩)

def depth (m n : ℕ) (ends : I → Occ (m+n)) (B i : ℕ) :=
  if h : i < m then distance m n ends B ((⟨i,h⟩ : Fin m).castAdd n) else 0

theorem depth_at (i : Fin m) :
    depth m n ends B i.val = distance m n ends B (i.castAdd n) := by
  rw [depth, dif_pos i.isLt]

theorem depth_distances (m n : ℕ) (ends : I → Occ (m+n)) (B : ℕ) :
    Distances m n ends (depth m n ends B) := by
  intro i j
  refine ⟨fun v => B - distance m n ends B v, ?_, ?_⟩
  · intro e u hu v hv
    have h := distance_nearest (ends:=ends) (B:=B) e v hv u hu
    dsimp only
    omega
  dsimp only
  rw [depth_at, distance_right, Nat.sub_zero, Nat.sub_add_cancel (distance_le _)]

/-- This characterizes all possible charges, even for disconnected graphs. -/
theorem distances_iff :
    Distances m n ends d ↔
    ∀ i : Fin m, ∀ j : Fin n, ∀ t, Path ends (j.natAdd m) (i.castAdd n) t → d i.val ≤ t := by
  constructor
  · intro h i j t hp
    obtain ⟨f, hf, hxy⟩ := h i j
    have hpath := hp.cost hf
    omega
  intro h i j
  obtain ⟨f, hf, hxy⟩ := depth_distances m n ends (d i.val) i j
  rw [depth_at] at hxy
  refine ⟨f, hf, le_trans (Nat.add_le_add_left ?_ _) hxy⟩
  rcases distance_spec (ends:=ends) (B:=d i.val) (i.castAdd n) with he | ⟨y, hy⟩
  · exact he.ge
  exact h i y _ hy

end Monitoring.Bond.Row
