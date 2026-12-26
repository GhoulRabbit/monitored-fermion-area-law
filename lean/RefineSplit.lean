import RefineWiener

/-! # Independent splitting of finite-dimensional Wiener records -/
noncomputable section
namespace Monitoring.Refine
open Finset Matrix Frame Clip Sector MeasureTheory Approximation Filter Topology
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ξ η μ : Measure Ω}
    {K L X Y : Ω → Mat k} {e d : ℝ}

open Bond
variable {J : Type} [Fintype J] {W : J → ℝ → Ω → ℝ} {lamp : ℕ → Ω → Bool}
    {q n m : ℕ} {t : ℕ → ℝ} {T C δ r : ℝ}

abbrev Record (J : Type) (q n : ℕ) := ((Fin n × J) → ℝ) × (Fin q → Bool)
abbrev noises (J : Type) [Fintype J] (n : ℕ) :=
  Measure.pi fun _ : Fin n × J => white
abbrev labels (q : ℕ) := Measure.pi fun _ : Fin q => (Measure.count : Measure Bool)

theorem split_sum {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (ρ : Measure Ω) [SigmaFinite ρ] (z : (A ⊕ B) ≃ D) :
    MeasurePreserving (fun p : D → Ω => (fun i => p (z (.inl i)),fun j => p (z (.inr j))))
      (Measure.pi fun _ : D => ρ)
      ((Measure.pi fun _ : A => ρ).prod (Measure.pi fun _ : B => ρ)) := by
  have h := (measurePreserving_piCongrLeft (fun _ => ρ) z).symm
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) z)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ B => ρ)).comp h

theorem split_noises (J : Type) [Fintype J] (n m : ℕ) :
    MeasurePreserving (fun p : (Fin (n+m) × J) → ℝ =>
      ((fun i : Fin n × J => p (Fin.castAdd m i.1,i.2)),
       (fun j : Fin m × J => p (Fin.natAdd n j.1,j.2))))
      (noises J (n+m)) ((noises J n).prod (noises J m)) := by
  let z : ((Fin n × J) ⊕ (Fin m × J)) ≃ (Fin (n+m) × J) :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))
  exact split_sum white z

theorem split_labels (q : ℕ) :
    MeasurePreserving (fun p : Fin (q+1) → Bool =>
      ((fun i : Fin q => p (Fin.castAdd 1 i)),p (Fin.last q)))
      (labels (q+1)) ((labels q).prod (Measure.count : Measure Bool)) := by
  have hp := split_sum (Measure.count : Measure Bool) (finSumFinEquiv (m:=q) (n:=1))
  have he := measurePreserving_piUnique (fun _ : Fin 1 => (Measure.count : Measure Bool))
  exact ((MeasurePreserving.id _).prod he).comp hp

def splitNoise (n m : ℕ) (p : Record J q (n+m)) : Record J q n × ((Fin m × J) → ℝ) :=
  (((fun i => p.1 (Fin.castAdd m i.1,i.2)),p.2),
    (fun i => p.1 (Fin.natAdd n i.1,i.2)))

def splitLamp (p : Record J (q+1) n) : Record J q n × Bool :=
  ((p.1,fun i => p.2 (Fin.castAdd 1 i)),p.2 (Fin.last q))

theorem splitNoise_law (J : Type) [Fintype J] (q n m : ℕ) :
    MeasurePreserving (splitNoise (J:=J) (q:=q) n m) (incrementLaw J q (n+m))
      ((incrementLaw J q n).prod (noises J m)) := by
  have hs := (split_noises J n m).prod (MeasurePreserving.id (labels q))
  have ha := measurePreserving_prodAssoc (noises J n) (noises J m) (labels q)
  have hb := (MeasurePreserving.id (noises J n)).prod
    (Measure.measurePreserving_swap (μ:=noises J m) (ν:=labels q))
  have hc := (measurePreserving_prodAssoc (noises J n) (labels q) (noises J m)).symm
    MeasurableEquiv.prodAssoc
  exact hc.comp (hb.comp (ha.comp hs))

theorem splitLamp_law (J : Type) [Fintype J] (q n : ℕ) :
    MeasurePreserving (splitLamp (J:=J) (q:=q) (n:=n)) (incrementLaw J (q+1) n)
      ((incrementLaw J q n).prod (Measure.count : Measure Bool)) := by
  have hs := (MeasurePreserving.id (noises J n)).prod (split_labels q)
  have ha := (measurePreserving_prodAssoc (noises J n) (labels q)
    (Measure.count : Measure Bool)).symm MeasurableEquiv.prodAssoc
  exact ha.comp hs

instance sf_records (J : Type) [Fintype J] (q n : ℕ) : SFinite (incrementLaw J q n) := by
  unfold incrementLaw
  infer_instance

theorem initial_law (J : Type) [Fintype J] :
    MeasurePreserving (fun _ : Record J 0 0 => ()) (incrementLaw J 0 0) (Measure.dirac ()) := by
  have hu : incrementLaw J 0 0 Set.univ = 1 := by
    change ((noises J 0).prod (labels 0)) Set.univ = 1
    rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]
    have he : (Set.univ : Set (Fin 0 → Bool)) = Set.univ.pi (fun _ => Set.univ) := by
      ext p; simp [Set.mem_pi]
    rw [he,labels,Measure.pi_pi]
    simp
  exact ⟨measurable_const,by rw [Measure.map_const,hu,one_smul]⟩

end Monitoring.Refine
