import RefineProduct
import BondMultiJump

/-!
# Canonical paired finite schedules

A schedule consists exclusively of independent finite Gaussian vectors
and the actual two counting labels per projection. No estimate involving
matrix integrals appears in its construction.
-/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond

structure RecordPair (k : ℕ) where
  Space : Type
  [meas : MeasurableSpace Space]
  law : Measure Space
  [sf : SFinite law]
  fine : Space → Mat k
  coarse : Space → Mat k

attribute [instance] RecordPair.meas RecordPair.sf

namespace RecordPair

def initial (k : ℕ) : RecordPair k where
  Space := Unit
  law := Measure.dirac ()
  fine := fun _ => 1
  coarse := fun _ => 1

def append (p q : RecordPair k) : RecordPair k where
  Space := p.Space × q.Space
  law := p.law.prod q.law
  fine := fun x => q.fine x.2 * p.fine x.1
  coarse := fun x => q.coarse x.2 * p.coarse x.1

def ringAt (i : Fin k) : RecordPair k where
  Space := Bool
  law := Measure.count
  fine := Bond.jump i
  coarse := Bond.jump i

def interval {I : Type} [Fintype I] (G : I → Atom k) (l r : List I) : RecordPair k where
  Space := I → ℝ
  law := Measure.pi fun _ : I => white
  fine := fineWord G l
  coarse := coarseWord G r

def estimate (p : RecordPair k) (e : ℝ) := Paired p.law p.fine p.coarse e

theorem estimate.append {p q : RecordPair k} (hp : p.estimate e) (hq : q.estimate d) :
    (p.append q).estimate (e + dim k ^ 2 * d) :=
  Paired.prod hp hq

theorem initial_estimate (k : ℕ) : (initial k).estimate 0 :=
  paired_self (one_complete (Measure.dirac ()))

theorem ring_estimate (i : Fin k) : (ringAt i).estimate 0 :=
  paired_self (Bond.jump_complete i)

end RecordPair

inductive Schedule (δ C : ℝ) : RecordPair k → ℝ → ℝ → Prop where
  | start : Schedule δ C (RecordPair.initial k) 0 0
  | ring {p : RecordPair k} {t r : ℝ} (h : Schedule δ C p t r) (i : Fin k) :
      Schedule δ C (p.append (.ringAt i)) t r
  | step {p : RecordPair k} {t r w : ℝ} {I : Type} [Fintype I] (G : I → Atom k)
      {l z : List I} (h : Schedule δ C p t r) (hw : 0 ≤ w) (hu : w ≤ δ)
      (hn : l.Nodup) (hp : l.Perm z) (hc : volumeCost G l ≤ C*w) :
      Schedule δ C (p.append (.interval G l z)) (t+w) (r+controlCost G l)
  | mono {p : RecordPair k} {t r T R : ℝ} (h : Schedule δ C p t r)
      (ht : t ≤ T) (hr : r ≤ R) : Schedule δ C p T R

variable {δ C t r : ℝ} {p : RecordPair k}

def total (k : ℕ) (C δ t r : ℝ) := dim k ^ 2 * (cellRate k C * δ * t + r)

theorem Schedule.estimate (h : Schedule δ C p t r) (hδ : 0 ≤ δ) :
    p.estimate (total k C δ t r) := by
  have hc : 0 ≤ cellRate k C := by unfold cellRate; positivity
  induction h with
  | start => simpa only [total,mul_zero,add_zero] using RecordPair.initial_estimate k
  | ring _ i ih =>
    simpa only [mul_zero,add_zero] using ih.append (RecordPair.ring_estimate i)
  | @step p t r w I _ G l z _ hw hu hn hp hv ih =>
    have ha : (RecordPair.interval G l z).estimate (cellRate k C*w^2 + controlCost G l) :=
      gaussian_cell G hn hp hv
    apply Paired.mono (ih.append ha)
    unfold total
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hw) hc
    linarith only [hh]
  | mono _ ht hr ih =>
    exact Paired.mono ih (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ht (mul_nonneg hc hδ)) hr) (sq_nonneg _))

/-- A physical record space only has to realize the joint finite-dimensional
law of the two products. Null sets in this representation are harmless. -/
def Realizes (ξ : Measure Ω) (K L : Ω → Mat k) (δ C t r : ℝ) : Prop :=
  entrywise K ∧ entrywise L ∧ ∃ p : RecordPair k, Schedule δ C p t r ∧
    ∃ f : Ω → p.Space, MeasurePreserving f ξ p.law ∧
      (fun ω => p.fine (f ω)) =ᵐ[ξ] K ∧ (fun ω => p.coarse (f ω)) =ᵐ[ξ] L

theorem Realizes.paired (h : Realizes ξ K L δ C t r) (hδ : 0 ≤ δ) :
    Paired ξ K L (total k C δ t r) := by
  obtain ⟨hk,hl,p,hp,f,hf,hk',hl'⟩ := h
  exact (Paired.pull (hp.estimate hδ) hf).replace_ae hk hl hk' hl'

end Monitoring.Refine
