import Monitoring.SectorTravel

/-! Conservation for every diagonal single-site outcome, including the two projectors. -/
noncomputable section
namespace Monitoring
open Matrix Finset
open scoped symmDiff Kronecker
variable {k : ℕ} {J : Type*} [DecidableEq J]

def response (i : Fin k) (v₀ v₁ : ℂ) (a : Occ k) : ℂ :=
  if i ∈ a then v₁ else v₀

def outcome (J : Type*) [DecidableEq J] (i : Fin k) (v₀ v₁ : ℂ) : Twin k J :=
  diagonal fun a => response i v₀ v₁ a.1

theorem response_pair (i j : Fin k) (v₀ v₁ : ℂ) (a b : Occ k) (h : j ∈ a ∆ b) :
    response i v₀ v₁ a * response i v₀ v₁ b =
      response i v₀ v₁ (a ∆ {j}) * response i v₀ v₁ (b ∆ {j}) := by
  by_cases e : i = j
  · subst i
    by_cases ha : j ∈ a <;> by_cases hb : j ∈ b <;>
      simp [response,mem_symmDiff,ha,hb,mul_comm] at h ⊢
  · simp [response,mem_symmDiff,e]

variable [Fintype J]

theorem single_outcome (i j : Fin k) (v₀ v₁ : ℂ) :
    conserved (siteG J j) (outcome J i v₀ v₁) := by
  rw [conserved,Commute,SemiconjBy,outcome,diagonal_kronecker_diagonal]
  ext a b
  rw [diagonal_mul,mul_diagonal]
  by_cases h : siteG J j a b = 0
  · simp [h]
  have e := h
  rw [siteG_entry] at e
  split at e
  next f =>
    rw [mul_comm (siteG J j a b),f.1,f.2.1]
    exact congrArg (· * siteG J j a b) (response_pair i j v₀ v₁ a.1.1 a.2.1 f.2.2)
  · contradiction

theorem outcome_conservation (i : Fin k) (v₀ v₁ : ℂ) (R : Occ k) :
    conserved (regionG J R) (outcome J i v₀ v₁) := by
  unfold conserved regionG
  apply Commute.sum_right
  intro j _
  exact single_outcome i j v₀ v₁

theorem zero_outcome (i : Fin k) (R : Occ k) :
    conserved (regionG J R) (outcome J i 1 0) := outcome_conservation i 1 0 R

theorem one_outcome (i : Fin k) (R : Occ k) :
    conserved (regionG J R) (outcome J i 0 1) := outcome_conservation i 0 1 R

end Monitoring
