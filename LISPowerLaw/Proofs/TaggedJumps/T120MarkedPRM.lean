module
public import LISPowerLaw.Proofs.TaggedJumps.T120SumPart
public import LISPowerLaw.Proofs.TaggedJumps.T120SubordinatorBridge
public import LISPowerLaw.Proofs.TaggedJumps.T120MarkIndependence
public import LISPowerLaw.Proofs.TaggedJumps.T120IndexedJumpMeasure
public import LISPowerLaw.Proofs.TaggedJumps.T120NoKilling
public import LISPowerLaw.Proofs.PoissonMarking.Base
public import LISPowerLaw.Proofs.PoissonMarking.Reindex

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.PoissonRM
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
/-- The tagged marked measure is a Poisson random measure by independent Bernoulli marking. -/
theorem taggedMarkedJumpMeasure_isPoissonRandomMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    IsPoissonRandomMeasure (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) := by
  let U₀ := hU.aemeasurable.mk U
  have hU₀eq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hU₀eq.symm
  have hU₀ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U₀ P :=
    hU_ind.congr Filter.EventuallyEq.rfl hU₀eq
  have hYmeas : Measurable (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) :=
    (measurable_pi_iff.mpr he_meas).prodMk hU.aemeasurable.measurable_mk
  have hYs : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) s P :=
    taggedPathTag_indep_signs P (fun ω t => e ω t) s U₀ (measurable_pi_iff.mpr he_meas) p hs hU₀law hes hU₀ind
  obtain ⟨J, x, hJ, hx, hmarked, hpath⟩ :=
    exists_indexed_marked_and_pathJumpMeasure
  have hreg := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hpos := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  have htag := LISPowerLaw.Proofs.TagBranching.ae_tag_interior_and_positive
    P e U₀ he_meas he hU₀law
  have hfin₀ : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      taggedLampertiXi (e ω) (U₀ ω) u ≠ ⊤ := by
    exact ae_taggedLampertiXi_finite_all P e U₀ he_meas he hU₀law
      (hU₀ind.comp measurable_fst measurable_id)
  let N₀ : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) := fun ω =>
    Measure.sum fun j : J (fun t => e ω t, U₀ ω) =>
      Measure.dirac (x j (fun t => e ω t, U₀ ω))
  have hN₀meas : Measurable N₀ :=
    LISPowerLaw.Proofs.PoissonMarking.measurable_unmarked_sum
      (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hYmeas J hJ x hx
  have hN₀path : N₀ =ᵐ[P] fun ω =>
      Subordinator.pathJumpMeasure
        (fun u => (taggedLampertiXi (e ω) (U₀ ω) u).toReal) := by
    filter_upwards [hreg, hpos, htag, hfin₀] with ω hr hp ht hf
    exact (hpath (e ω) (U₀ ω) hr (fun v hv => hp v hv.1 hv.2) ht.1 hf).symm
  have hPathU₀ind : IndepFun (fun ω t => e ω t) U₀ P :=
    hU₀ind.comp measurable_fst measurable_id
  obtain ⟨hPathPRM, hPathMeas⟩ := taggedPathJumpMeasure_isLaplacePRM
    (taggedLampertiXi_isSubordinatorLM P e U₀ he_meas he hU₀law hPathU₀ind)
  have hN₀PRM : IsLaplacePRM N₀ P (lebesgueNNRealM.prod levyMeasureTagged) :=
    IsLaplacePRM.of_map_eq hPathPRM hPathMeas hN₀meas.aemeasurable
      (Measure.map_congr hN₀path)
  have h0 := LISPowerLaw.Proofs.PoissonMarking.isLaplacePRM_mark
    (bernoulliMeasure Sign.plus Sign.minus p)
    (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hYmeas s hs hYs J hJ x hx hN₀PRM
  let Nm : Ω → Measure ((ℝ≥0 × Set.Ioi (0 : ℝ)) × Sign) := fun ω =>
    Measure.sum fun j : J (fun t => e ω t, U₀ ω) =>
      Measure.dirac (x j (fun t => e ω t, U₀ ω), s ω j)
  have hNmmeas : AEMeasurable Nm P :=
    LISPowerLaw.Proofs.PoissonMarking.aemeasurable_marked_sum
      (bernoulliMeasure Sign.plus Sign.minus p)
      (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hYmeas s hs J hJ x hx
  have h0left := LISPowerLaw.Proofs.PoissonMarking.isLaplacePRM_mark
    (bernoulliMeasure Sign.plus Sign.minus p)
    (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hYmeas s hs hYs J hJ x hx hN₀PRM
  let Nright : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun ω =>
    (Nm ω).map MeasurableEquiv.prodAssoc
  letI : SigmaFinite ((lebesgueNNRealM.prod levyMeasureTagged).prod
      (bernoulliMeasure Sign.plus Sign.minus p)) := inferInstance
  letI : SigmaFinite (((lebesgueNNRealM.prod levyMeasureTagged).prod
      (bernoulliMeasure Sign.plus Sign.minus p)).map MeasurableEquiv.prodAssoc) :=
    MeasurableEquiv.prodAssoc.measurableEmbedding.sigmaFinite_map
  have h0 : IsLaplacePRM Nright P
      (lebesgueNNRealM.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) := by
    have hmap := IsLaplacePRM.map h0left MeasurableEquiv.prodAssoc.measurable
    simpa only [Measure.prodAssoc_prod] using hmap
  have hNrightmeas : AEMeasurable Nright P :=
    (Measure.measurable_map _ MeasurableEquiv.prodAssoc.measurable).comp_aemeasurable hNmmeas
  have htagEq : Nright =ᵐ[P] fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω) := by
    filter_upwards [hreg, hpos, htag, hU₀eq] with ω hr hp ht hUω
    have hrep := hmarked (e ω) (s ω) (U₀ ω) hr
      (fun v hv => hp v hv.1 hv.2) ht.1
    rw [← hUω] at hrep
    change (Measure.sum fun j : J (fun t => e ω t, U₀ ω) =>
        Measure.dirac (x j (fun t => e ω t, U₀ ω), s ω j)).map
          MeasurableEquiv.prodAssoc = taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
    rw [← hUω]
    rw [Measure.map_sum (MeasurableEquiv.prodAssoc.measurable.aemeasurable)]
    simpa [MeasurableEquiv.prodAssoc] using hrep.symm
  have htagmeas : AEMeasurable
      (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P :=
    hNrightmeas.congr htagEq
  exact IsLaplacePRM.of_map_eq h0 hNrightmeas htagmeas (Measure.map_congr htagEq.symm)

end LISPowerLaw.Proofs.TaggedJumps

end
