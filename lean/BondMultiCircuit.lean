import BondMultiHermitian

/-! A finite layer described by its physical gate sequence. The
two edge counters are the integrated norm of the deterministic
coefficient and the integrated squared noise norm. No counter
depends on the observation, the contour, the graph search, or
the matrix on which the instrument will act. -/
noncomputable section
namespace Monitoring.Bond
open Matrix Finset MeasureTheory Frame Clip Sector Twist Frontier
open scoped Classical
variable {k : ℕ} {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

inductive Circuit (ends : I → Occ k) :
    {Ω : Type} → [MeasurableSpace Ω] → Measure Ω →
    ((I → ℂ) → Ω → Mat k) → (I → ℝ) → (I → ℝ) → (Fin k → ℝ) → Prop
  | meter {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω} {u v : Ω → ℂ} {p : ℝ}
      (i : Fin k) (h : SiteLaw ξ u v p) :
      Circuit ends ξ (fun _ ω => twoValues i (u ω) (v ω)) 0 0 (atom i p)
  | drive {D A : Mat k} {e : I} {b dt : ℝ} (hg : supportedPair ends e D A)
      (h : (D+A)ᴴ = D+A) (hp : normCap (D+A) b) (ht : 0 ≤ dt) :
      Circuit ends white (spindle D A e (fun _ => dt)) (atom e (dt*b)) 0 0
  | shake {D A : Mat k} {e : I} {b dt : ℝ} (hg : supportedPair ends e D A)
      (h : (D+A)ᴴ = D+A) (hp : normCap (D+A) b) (ht : 0 ≤ dt) :
      Circuit ends white (spindle D A e (whiteStep dt)) 0 (atom e (dt*b^2)) 0
  | fresh {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} [SFinite ξ] [SFinite η]
      {K : (I → ℂ) → Ω → Mat k} {L : (I → ℂ) → Λ → Mat k}
      {d₁ d₂ v₁ v₂ : I → ℝ} {p₁ p₂ : Fin k → ℝ}
      (hK : Circuit ends ξ K d₁ v₁ p₁) (hL : Circuit ends η L d₂ v₂ p₂) :
      Circuit ends (ξ.prod η) (fun y v => L y v.2 * K y v.1)
        (d₂+d₁) (v₂+v₁) (p₂+p₁)
  | pull {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
      {ξ : Measure Ω} {η : Measure Λ} {K : (I → ℂ) → Ω → Mat k}
      {d v : I → ℝ} {p : Fin k → ℝ} {f : Λ → Ω}
      (hK : Circuit ends ξ K d v p) (hf : MeasurePreserving f η ξ) :
      Circuit ends η (fun y w => K y (f w)) d v p

variable {Ω : Type} [MeasurableSpace Ω] {ξ : Measure Ω}
    {ends : I → Occ k} {K : (I → ℂ) → Ω → Mat k}
    {d v : I → ℝ} {p : Fin k → ℝ} {h ν a : ℝ}

def spend (R : ℝ) (d v : I → ℝ) (e : I) :=
  2*R*d e + 2*(R^2+1/4)*v e

omit [DecidableEq I] in
theorem spend_add (R : ℝ) (d₁ d₂ v₁ v₂ : I → ℝ) :
    spend R (d₂+d₁) (v₂+v₁) = spend R d₂ v₂ + spend R d₁ v₁ := by
  funext e
  simp only [spend,Pi.add_apply]
  ring

theorem Circuit.net (hc : Circuit ends ξ K d v p) (R : ℝ) :
    Net J ends R ξ K (spend R d v) p := by
  induction hc with
  | meter i h =>
    have hz : spend R (0 : I → ℝ) 0 = 0 := by ext; simp [spend]
    rw [hz]
    exact h.net i
  | @drive D A e b dt hg h hp ht =>
    obtain ⟨hd,ha,hm⟩ := hg.unpack h hp
    have he : spend R (atom e (dt*b)) 0 = atom e (dt*(2*R*b)) := by
      funext z
      by_cases hn : e = z <;> simp [spend,atom,hn]
      ring
    rw [he]
    exact hg.drive hd ha hp hm ht R
  | @shake D A e b dt hg h hp ht =>
    obtain ⟨hd,ha,hm⟩ := hg.unpack h hp
    have he : spend R 0 (atom e (dt*b^2)) = atom e (dt*(2*(R^2+1/4)*b^2)) := by
      funext z
      by_cases hn : e = z <;> simp [spend,atom,hn]
      ring
    rw [he]
    exact hg.shake hd ha hp hm ht R
  | fresh _ _ ih il =>
    rw [spend_add]
    exact ih.fresh il
  | pull _ hf ih => exact ih.pull hf

def circuitLayer (ends : I → Occ k) (ξ : Measure Ω) (K : (I → ℂ) → Ω → Mat k) (h ν a : ℝ) :=
  ∃ d v p, Circuit ends ξ K d v p ∧
    (∀ e, d e ≤ h*(1/(2*a))) ∧ (∀ e, v e ≤ ν*(1/(2*a))) ∧
    ∀ i, a*(1/(2*a)) ≤ p i

theorem circuitLayer.word (hK : circuitLayer ends ξ K h ν a) : gates ends K := by
  obtain ⟨_,_,_,hc,_⟩ := hK
  exact (hc.net (J:=Unit) 0).word

theorem circuitLayer.entries (hK : circuitLayer ends ξ K h ν a) (y : I → ℂ) : entrywise (K y) := by
  obtain ⟨_,_,_,hc,_⟩ := hK
  exact (hc.net (J:=Unit) 0).entries y

theorem circuitLayer.complete (hK : circuitLayer ends ξ K h ν a) (A : Finset I) :
    Sector.complete ξ (K (activate A)) := by
  obtain ⟨_,_,_,hc,_⟩ := hK
  exact (hc.net (J:=Unit) 0).complete A

end Monitoring.Bond