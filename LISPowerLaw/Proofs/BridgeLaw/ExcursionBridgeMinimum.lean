module

public import LISPowerLaw.Proofs.BridgeLaw.VervaatProductLaw
public import LISPowerLaw.Proofs.BridgeLaw.BridgeShiftMinimum
public import LISPowerLaw.Proofs.Regularity.PathMeasurability

/-! Transfer uniform excursion sampling to the bridge's minimum-centered product law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

/-- A continuous-path version of the Vervaat bridge has the same uniform evaluation law as
evaluating the Vervaat transform on the bridge-path/uniform-time product. -/
theorem map_uniform_eval_continuousVervaatVersion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B V : Ω → C(I, ℝ)} (hB : Measurable B) (hV : Measurable V)
    (hVeq : ∀ᵐ ω ∂P, ∀ t : I, V ω t = vervaat (B ω) t) :
    ((P.map V).prod (volume : Measure I)).map
        (fun p : C(I, ℝ) × I => p.1 p.2) =
      ((P.map B).prod (volume : Measure I)).map productVervaatEval := by
  let Q : Measure (Ω × I) := P.prod (volume : Measure I)
  have hpairV : Measurable fun z : Ω × I => (V z.1, z.2) :=
    hV.comp measurable_fst |>.prodMk measurable_snd
  have hpairB : Measurable fun z : Ω × I => (B z.1, z.2) :=
    hB.comp measurable_fst |>.prodMk measurable_snd
  have hprodV : (P.map V).prod (volume : Measure I) =
      Q.map (fun z : Ω × I => (V z.1, z.2)) := by
    change (P.map V).prod (volume : Measure I) =
      (P.prod (volume : Measure I)).map (Prod.map V id)
    simpa using Measure.map_prod_map P (volume : Measure I) (hf := hV) (hg := measurable_id)
  have hprodB : (P.map B).prod (volume : Measure I) =
      Q.map (fun z : Ω × I => (B z.1, z.2)) := by
    change (P.map B).prod (volume : Measure I) =
      (P.prod (volume : Measure I)).map (Prod.map B id)
    simpa using Measure.map_prod_map P (volume : Measure I) (hf := hB) (hg := measurable_id)
  have hEval : Measurable (fun p : C(I, ℝ) × I => p.1 p.2) := by fun_prop
  have hEvalV : Measurable fun z : Ω × I => V z.1 z.2 :=
    hEval.comp hpairV
  have hEvalB : Measurable fun z : Ω × I => productVervaatEval (B z.1, z.2) :=
    measurable_productVervaatEval.comp hpairB
  have hEqSet : MeasurableSet {z : Ω × I | V z.1 z.2 =
      productVervaatEval (B z.1, z.2)} := measurableSet_eq_fun hEvalV hEvalB
  have hsections : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume : Measure I),
      V ω t = vervaat (B ω) t := by
    filter_upwards [hVeq] with ω hω
    exact Filter.Eventually.of_forall hω
  have hprodAE : ∀ᵐ z ∂Q, V z.1 z.2 = productVervaatEval (B z.1, z.2) := by
    have h := (Measure.ae_prod_iff_ae_ae hEqSet).2 hsections
    simpa [Q, productVervaatEval] using h
  have hmapEq : Q.map (fun z : Ω × I => V z.1 z.2) =
      Q.map (fun z : Ω × I => productVervaatEval (B z.1, z.2)) :=
    Measure.map_congr hprodAE
  rw [hprodV, hprodB]
  calc
    (Q.map fun z : Ω × I => (V z.1, z.2)).map
        (fun p : C(I, ℝ) × I => p.1 p.2) = Q.map (fun z => V z.1 z.2) := by
      rw [AEMeasurable.map_map_of_aemeasurable hEval.aemeasurable hpairV.aemeasurable]
      congr 1
    _ = Q.map (fun z => productVervaatEval (B z.1, z.2)) := hmapEq
    _ = (Q.map fun z : Ω × I => (B z.1, z.2)).map productVervaatEval := by
      rw [AEMeasurable.map_map_of_aemeasurable
        measurable_productVervaatEval.aemeasurable hpairB.aemeasurable]
      congr 1

/-- An excursion represented by a Vervaat bridge has the bridge minimum-centered evaluation law. -/
theorem hasLaw_excursion_at_uniform_eq_bridgeMinimumCentered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : Ω' → C(I, ℝ)} (hB : Measurable B)
    (hloop : ∀ᵐ f ∂(P'.map B), f 0 = f 1)
    (e : Ω → C(I, ℝ)) (heval : ∀ t : I, Measurable fun ω => e ω t)
    (hVRaw : AEMeasurable (fun ω' => vervaat (B ω')) P')
    (hVcont : ∀ᵐ ω' ∂P', Continuous (vervaat (B ω')))
    (hmap : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω' => vervaat (B ω'))) (U : Ω → I)
    (hU : HasLaw U (volume : Measure I) P)
    (hInd : IndepFun (fun ω t => e ω t) U P) :
    HasLaw (fun ω => e ω (U ω))
      ((Measure.prod (P'.map B) (volume : Measure I)).map productMinCenteredEval) P := by
  have heC : AEMeasurable e P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (heval t).aemeasurable) (fun ω => (e ω).continuous)
  have hPathInd : IndepFun e U P := indepFun_excursionPath_uniform e U hInd
  let Vraw : Ω' → I → ℝ := fun ω' t => vervaat (B ω') t
  have hVRaw' : AEMeasurable Vraw P' := by simpa [Vraw] using hVRaw
  have hVcont' : ∀ᵐ ω' ∂P', Continuous (Vraw ω') := by
    simpa [Vraw] using hVcont
  obtain ⟨V, hV, hVeq⟩ :=
    LISPowerLaw.Proofs.Regularity.exists_measurable_continuous_path_version
      hVRaw' hVcont'
  have hVrawEq : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω' => ((V ω' : C(I, ℝ)) : I → ℝ)) := by
    have hVeq' : Vraw =ᵐ[P'] fun ω' => ((V ω' : C(I, ℝ)) : I → ℝ) := by
      filter_upwards [hVeq] with ω' hω'
      exact hω'.symm
    calc
      P.map (fun ω => (e ω : I → ℝ)) = P'.map Vraw := hmap
      _ = P'.map (fun ω' => ((V ω' : C(I, ℝ)) : I → ℝ)) := Measure.map_congr hVeq'
  have hPathLaw : P.map e = P'.map V :=
    LISPowerLaw.Proofs.Regularity.map_eq_of_raw_path_map_eq heC hV.aemeasurable hVrawEq
  have hsample := hasLaw_randomPath_at_independent_uniform heC hU hPathInd
  rw [hPathLaw] at hsample
  have hVeq' : ∀ᵐ ω' ∂P', ∀ t : I, V ω' t = vervaat (B ω') t := by
    filter_upwards [hVeq] with ω' hω' t
    simpa [Vraw] using congrFun hω' t
  have hVLaw := map_uniform_eval_continuousVervaatVersion hB hV hVeq'
  have hprod := map_productVervaatEval_eq_minCentered hloop
  refine ⟨hsample.aemeasurable, ?_⟩
  rw [hsample.map_eq, hVLaw, hprod]

/-- The excursion at an independent uniform time has the Rayleigh density. -/
theorem hasLaw_excursion_at_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (heval : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (U : Ω → I)
    (hU : HasLaw U (volume : Measure I) P)
    (hInd : IndepFun (fun ω t => e ω t) U P) :
    HasLaw (fun ω => e ω (U ω))
      ((volume : Measure ℝ).withDensity fun a =>
        ENNReal.ofReal (Set.indicator (Set.Ici 0)
          (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) P := by
  obtain ⟨Ω', mΩ', P', W, hcont, hP, hP', hW, hE, hV, hmap⟩ := he
  let Braw : Ω' → C(I, ℝ) := fun ω' => bridgePath W hcont ω'
  have hBraw : AEMeasurable Braw P' :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  let B : Ω' → C(I, ℝ) := hBraw.aestronglyMeasurable.mk Braw
  have hB : Measurable B := hBraw.aestronglyMeasurable.measurable_mk
  have hBrawEq : Braw =ᵐ[P'] B := hBraw.aestronglyMeasurable.ae_eq_mk
  have hEndRaw : ∀ᵐ ω' ∂P', Braw ω' 0 = Braw ω' 1 :=
    LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont
  have hEnd : ∀ᵐ ω' ∂P', B ω' 0 = B ω' 1 := by
    filter_upwards [hBrawEq, hEndRaw] with ω' hEq hLoop
    simpa [hEq] using hLoop
  have hloop : ∀ᵐ f ∂(P'.map B), f 0 = f 1 := by
    have heqSet : MeasurableSet {f : C(I, ℝ) | f 0 = f 1} :=
      measurableSet_eq_fun (continuous_eval_const (0 : I)).measurable
        (continuous_eval_const (1 : I)).measurable
    have hset : MeasurableSet {f : C(I, ℝ) | f 0 ≠ f 1} := by
      have hsetEq : {f : C(I, ℝ) | f 0 ≠ f 1} =
          {f : C(I, ℝ) | f 0 = f 1}ᶜ := by
        ext f
        simp
      rw [hsetEq]
      exact heqSet.compl
    have hzero : (P'.map B) {f : C(I, ℝ) | f 0 ≠ f 1} = 0 := by
      rw [Measure.map_apply hB hset]
      exact (ae_iff.mp hEnd)
    exact ae_iff.mpr hzero
  have hVRaw : AEMeasurable (fun ω' => vervaat (B ω')) P' :=
    LISPowerLaw.Proofs.BridgeDecomp.measurable_vervaat_raw.aemeasurable.comp_aemeasurable
      hB.aemeasurable
  have hVcont : ∀ᵐ ω' ∂P', Continuous (vervaat (B ω')) := by
    filter_upwards [hEnd] with ω' hLoop
    exact LISPowerLaw.Brownian.continuous_vervaat (B ω') hLoop
  have hmap' : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω' => vervaat (B ω')) := by
    have hVmap : P'.map (fun ω' => vervaat (Braw ω')) =
        P'.map (fun ω' => vervaat (B ω')) := by
      apply Measure.map_congr
      filter_upwards [hBrawEq] with ω' hEq
      exact congrArg vervaat hEq
    exact hmap.trans hVmap
  have hExcMin := hasLaw_excursion_at_uniform_eq_bridgeMinimumCentered
    hB hloop e heval hVRaw hVcont hmap' U hU hInd
  let Q : Measure (Ω' × I) := P'.prod (volume : Measure I)
  let Wlift : ℝ≥0 → Ω' × I → ℝ := fun t z => W t z.1
  have hWlift : IsBrownianReal Wlift Q := by
    change IsBrownianReal (fun (t : ℝ≥0) (z : Ω' × I) => W t z.1)
      (P'.prod (volume : Measure I))
    exact isBrownianReal_fst_prod hW
  have hcontLift : ∀ z : Ω' × I, Continuous fun t => Wlift t z :=
    fun z => hcont z.1
  have hVlift : HasLaw Prod.snd (volume : Measure I) Q :=
    (MeasureTheory.measurePreserving_snd
      (μ := P') (ν := (volume : Measure I))).hasLaw
  have hWVlift : IndepFun (fun z t => W t z.1) Prod.snd Q :=
    indepFun_brownian_fst_snd_prod hW hcont
  have hMinLaw := hasLaw_bridgeMinimumCentered_uniform
    hWlift hcontLift Prod.snd hVlift hWVlift
  have hmu : P'.map Braw = P'.map B := Measure.map_congr hBrawEq
  have htarget :
      ((Measure.prod (P'.map B) (volume : Measure I)).map productMinCenteredEval) =
      ((Measure.prod (P'.map Braw) (volume : Measure I)).map productMinCenteredEval) := by
    rw [hmu]
  have hfstLaw : Measure.map Prod.fst Q = P' := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hBfst : AEMeasurable (fun z : Ω' × I => Braw z.1) Q := by
    have hBmap : AEMeasurable Braw (Measure.map Prod.fst Q) := by
      rw [hfstLaw]
      exact hBraw
    exact hBmap.comp_aemeasurable measurable_fst.aemeasurable
  have hpairBraw : AEMeasurable (fun z : Ω' × I => (Braw z.1, z.2)) Q :=
    hBfst.prodMk measurable_snd.aemeasurable
  have hprodBraw : (P'.map Braw).prod (volume : Measure I) =
      Q.map (fun z : Ω' × I => (Braw z.1, z.2)) := by
    change (P'.map Braw).prod (volume : Measure I) =
      (P'.prod (volume : Measure I)).map (Prod.map Braw id)
    simpa using Measure.map_prod_map_of_aemeasurable
      (μa := P') (μc := (volume : Measure I))
      (hf := hBraw) (hg := measurable_id.aemeasurable)
  have hprodMin :
      ((P'.map Braw).prod (volume : Measure I)).map productMinCenteredEval =
      Q.map (fun z : Ω' × I =>
        bridgePath Wlift hcontLift z (Prod.snd z) -
          pathMinimum (bridgePath Wlift hcontLift z)) := by
    rw [hprodBraw]
    calc
      (Q.map fun z : Ω' × I => (Braw z.1, z.2)).map productMinCenteredEval =
          Q.map (fun z => productMinCenteredEval (Braw z.1, z.2)) := by
        rw [AEMeasurable.map_map_of_aemeasurable
          measurable_productMinCenteredEval.aemeasurable hpairBraw]
        congr 1
      _ = Q.map (fun z : Ω' × I =>
          bridgePath Wlift hcontLift z (Prod.snd z) -
            pathMinimum (bridgePath Wlift hcontLift z)) := by
        congr 1
        funext z
        change Braw z.1 z.2 - Braw z.1 (firstArgmin (Braw z.1)) =
          Braw z.1 z.2 - pathMinimum (Braw z.1)
        rw [pathMinimum_eq_firstArgmin]
  refine ⟨hExcMin.aemeasurable, ?_⟩
  calc
    P.map (fun ω => e ω (U ω)) =
        (Measure.prod (P'.map B) (volume : Measure I)).map productMinCenteredEval :=
      hExcMin.map_eq
    _ = (Measure.prod (P'.map Braw) (volume : Measure I)).map productMinCenteredEval := htarget
    _ = Q.map (fun z : Ω' × I =>
        bridgePath Wlift hcontLift z (Prod.snd z) -
          pathMinimum (bridgePath Wlift hcontLift z)) := hprodMin
    _ = (volume : Measure ℝ).withDensity (fun a =>
        ENNReal.ofReal (Set.indicator (Set.Ici 0)
          (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) := hMinLaw.map_eq

/-- The excursion at an independent uniform time has the Rayleigh Gamma moments. -/
theorem moment_excursion_at_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (heval : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (U : Ω → I)
    (hU : HasLaw U (volume : Measure I) P)
    (hInd : IndepFun (fun ω t => e ω t) U P) (k : ℕ) :
    ∫ ω, e ω (U ω) ^ k ∂P =
      2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
  exact moment_of_hasLaw_excursionDensity k
    (hasLaw_excursion_at_uniform e heval he U hU hInd)

end LISPowerLaw.Proofs.BridgeLaw

end
