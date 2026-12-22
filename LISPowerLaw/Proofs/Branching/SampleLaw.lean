module

public import LISPowerLaw.Proofs.Branching.ChildSigns
public import LISPowerLaw.Proofs.Branching.OutsideFactor
public import LISPowerLaw.Proofs.Branching.ExtraData

/-! Product laws on continuous paths, tags and independent marks. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def tagsLaw (k : ℕ) := Measure.pi fun _ : Fin k => (volume : Measure I)

instance : IsProbabilityMeasure (tagsLaw k) := by unfold tagsLaw; infer_instance

def sampleLaw (Q : Measure C(I, ℝ)) (p : I) (k : ℕ) : Measure (Sample k) :=
  (Q.prod (tagsLaw k)).prod (markLaw p)

instance (Q : Measure C(I, ℝ)) [IsProbabilityMeasure Q] (p : I) :
    IsProbabilityMeasure (sampleLaw Q p k) := by unfold sampleLaw; infer_instance

def signedLaw (Q : Measure C(I, ℝ)) (p : I) :=
  (Q.prod (markLaw p)).map fun z => full z.1 z.2

instance (Q : Measure C(I, ℝ)) [IsProbabilityMeasure Q] (p : I) :
    IsProbabilityMeasure (signedLaw Q p) :=
  ⟨by rw [signedLaw, Measure.map_apply (meas_full measurable_fst measurable_snd) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem sample_laws (P : Measure Ω) [IsProbabilityMeasure P] (p : I)
    (e : Ω → C(I, ℝ)) (s : Ω → Marks) (U : Ω → Fin k → I) (he : Measurable e)
    (hs : HasLaw s (markLaw p) P) (hes : IndepFun (fun ω => ⇑(e ω)) s P)
    (hU : HasLaw U (tagsLaw k) P)
    (hind : IndepFun (fun ω => (⇑(e ω),s ω)) U P) :
    HasLaw (fun ω => ((e ω,U ω),s ω)) (sampleLaw (P.map e) p k) P ∧
    P.map (fun ω => full (e ω) (s ω)) = signedLaw (P.map e) p := by
  obtain ⟨R,hR,hRe⟩ := raw_factor (measurable_id (α := C(I, ℝ)))
  have hr : ∀ ω, R (e ω) = e ω := fun ω => (hRe (e ω)).symm
  have h1 : IndepFun e s P := by
    simpa only [Function.comp_def,hr,id_eq] using hes.comp hR measurable_id
  have h2 : IndepFun (fun ω => (e ω,s ω)) U P := by
    simpa only [Function.comp_def,hr,id_eq] using hind.comp
      ((hR.comp measurable_fst).prodMk measurable_snd) measurable_id
  have hQ : HasLaw e (P.map e) P := ⟨he.aemeasurable,rfl⟩
  have hpair := h1.hasLaw_prod hQ hs
  have hall := h2.hasLaw_prod hpair hU
  have hp : MeasurePreserving (fun z : (C(I, ℝ) × Marks) × (Fin k → I) =>
      ((z.1.1,z.2),z.1.2)) (((P.map e).prod (markLaw p)).prod (tagsLaw k))
      (sampleLaw (P.map e) p k) := by
    have : IsProbabilityMeasure (P.map e) := hQ.isProbabilityMeasure_iff.mp inferInstance
    exact (measurePreserving_prodAssoc (P.map e) (tagsLaw k) (markLaw p)).symm.comp
      (((MeasurePreserving.id (P.map e)).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc (P.map e) (markLaw p) (tagsLaw k)))
  refine ⟨hp.hasLaw.comp hall,?_⟩
  unfold signedLaw
  rw [← hpair.map_eq, AEMeasurable.map_map_of_aemeasurable
    (meas_full measurable_fst measurable_snd).aemeasurable hpair.aemeasurable]
  rfl

theorem excursion_transport {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q] {P : Measure Ω} {e : Ω → C(I, ℝ)}
    (he : Measurable e) (hexc : IsBrownianExcursion e P)
    {g : X → C(I, ℝ)} (hg : Measurable g) (heq : Q.map g = P.map e) :
    IsBrownianExcursion g Q := by
  obtain ⟨Y,mY,ν,W,hW,_,hν,hB,_,ha,hm⟩ := hexc
  have hraw : Measurable (fun f : C(I, ℝ) => ⇑f) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable
  refine ⟨Y,mY,ν,W,hW,inferInstance,hν,hB,(hraw.comp hg).aemeasurable,ha,?_⟩
  rw [← hm,← Function.comp_def (fun f : C(I, ℝ) => ⇑f) g,
    ← Function.comp_def (fun f : C(I, ℝ) => ⇑f) e,← Measure.map_map hraw hg,
    ← Measure.map_map hraw he,heq]

def plug (i : Fin k) (u : Fin k → I) (z : C(I, ℝ) × I) (s : Marks) : Sample k :=
  ((z.1, Function.update u i z.2),s)

theorem meas_plug (i : Fin k) (u : Fin k → I) :
    Measurable fun z : (C(I, ℝ) × I) × Marks => plug i u z.1 z.2 :=
  (measurable_fst.fst.prodMk ((measurable_update u).comp measurable_fst.snd)).prodMk measurable_snd

theorem lintegral_resample (i : Fin k) (F : (Fin k → I) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ u, F u ∂tagsLaw k = ∫⁻ u, ∫⁻ t, F (Function.update u i t) ∂(volume : Measure I)
      ∂tagsLaw k := by
  unfold tagsLaw
  apply lintegral_eq_of_lmarginal_eq {i} hF (hF.comp measurable_update').lintegral_prod_right'
  funext u
  rw [lmarginal_singleton,lmarginal_singleton]
  simp [Function.update_idem]

theorem lintegral_sample (Q : Measure C(I, ℝ)) [IsProbabilityMeasure Q] (p : I)
    (i : Fin k) (F : Sample k → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂sampleLaw Q p k =
      ∫⁻ u, ∫⁻ z, ∫⁻ s, F (plug i u z s) ∂markLaw p
        ∂Q.prod (volume : Measure I) ∂tagsLaw k := by
  let G := fun z : C(I, ℝ) × (Fin k → I) => ∫⁻ s, F (z,s) ∂markLaw p
  have hG : Measurable G := hF.lintegral_prod_right'
  rw [sampleLaw,lintegral_prod _ hF.aemeasurable,lintegral_prod_symm' _ hG]
  rw [lintegral_resample i _ (hG.lintegral_prod_left' (μ := Q))]
  apply lintegral_congr
  intro u
  exact (lintegral_prod_symm' _ (hG.comp
    (measurable_fst.prodMk ((measurable_update u).comp measurable_snd)))).symm

end

end LISPowerLaw.Proofs.Branching

end
