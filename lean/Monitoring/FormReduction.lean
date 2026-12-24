import Monitoring.FormAction

/-! A reduction to a spectral problem in dimension twice the number of sites. -/
noncomputable section
namespace Monitoring.Frame
open Matrix Finset
variable {k : ℕ}

abbrev Axes (k : ℕ) := Mode k → Mode k → ℝ

def alongAxis (P : Axes k) (i : Mode k) : Mat k :=
  lin (fun j => P i j)

def pairVector (P : Axes k) (i : Fin k) : Mode k → ℂ :=
  fun j => (P (i,false) j : ℂ) - Complex.I * (P (i,true) j : ℂ)

def orthAxes (P : Axes k) : Prop :=
  ∀ i j, ∑ a, P i a * P j a = if j = i then 1 else 0

theorem axes_car {P : Axes k} (ho : orthAxes P) : majoranaRelations (alongAxis P) := by
  intro i j
  rw [alongAxis,alongAxis,car_lin]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,ho i j]
  split <;> simp

theorem axes_star (P : Axes k) (i : Mode k) : (alongAxis P i)ᴴ = alongAxis P i := by
  simp [alongAxis,lin_star]

theorem axes_mem (P : Axes k) (i : Mode k) : alongAxis P i ∈ modes k :=
  (modes k).sum_mem (fun j _ => (modes k).smul_mem _ (mode_mem j))

theorem creation_axis (P : Axes k) (i : Fin k) :
    creation (alongAxis P) i = (2 : ℂ)⁻¹ • lin (pairVector P i) := by
  simp only [creation,alongAxis,lin,pairVector,sub_smul,Finset.sum_sub_distrib,
    Finset.smul_sum,smul_smul,mul_assoc]

theorem transports.eigen {A : Mat k} {R : Coeff k} (h : transports A R)
    (P : Axes k) (i : Fin k) (q : ℂ)
    (he : R *ᵥ pairVector P i = q • pairVector P i) :
    A * creation (alongAxis P) i = q • (creation (alongAxis P) i * A) := by
  have sl (x : Mode k → ℂ) : lin (q • x) = q • lin x := by
    simp [lin,Finset.smul_sum,smul_smul]
  rw [creation_axis,mul_smul_comm,h.apply,he,sl,smul_mul_assoc,smul_mul_assoc,
    smul_comm (2 : ℂ)⁻¹ q]

def paired_spectrum (k : ℕ) : Prop :=
  ∀ R : Coeff k, Rᵀ * R = 1 →
    ∃ (P : Axes k) (r : Box k), orthAxes P ∧ (∀ i, (r i).val ≠ 0) ∧
      ∀ i, (Rᴴ * R) *ᵥ pairVector P i = ((r i).val : ℂ)^2 • pairVector P i

theorem normal_form_of_pairs (hp : paired_spectrum k) : normalized_form_problem k := by
  intro A ha
  obtain ⟨R,hR⟩ := chosen_action ha.2.1
  obtain ⟨P,r,ho,hr,he⟩ := hp R (hR.car ha.1)
  apply admits_of_modes ha (axes_car ho) (axes_star P) (axes_mem P) r hr
  intro i
  exact ((hR.adjoint ha.1).mul hR).eigen P i _ (he i)

end Monitoring.Frame
