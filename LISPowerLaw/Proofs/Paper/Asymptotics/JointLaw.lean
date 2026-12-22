module

public import LISPowerLaw.Proofs.LawTransfer.ExcursionLaw
public import LISPowerLaw.Proofs.LawTransfer.PermutationLaw
public import LISPowerLaw.Proofs.TwoTagBranching.T155SameCell
public import LISPowerLaw.Proofs.CellMeasurability.SurvivalGate

/-! Joint-law transfer for the common Brownian excursion, sign sequence, and uniform tags. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal NNReal
open LISPowerLaw

/-- The joint law of an excursion, its independent sign sequence, and an independent tag is
determined by their marginals. -/
theorem excursionSignTag_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (U' : Ω' → I)
    (he : IsBrownianExcursion e P) (he' : IsBrownianExcursion e' P')
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he'_meas : ∀ t : I, Measurable fun ω' => e' ω' t)
    {μ : Measure (ℕ → Sign)}
    (hs : HasLaw s μ P) (hs' : HasLaw s' μ P')
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hes' : IndepFun (fun ω' t => e' ω' t) s' P')
    (hU : HasLaw U (volume : Measure I) P) (hU' : HasLaw U' (volume : Measure I) P')
    (hUind : IndepFun (fun ω => (e ω, s ω)) U P)
    (hU'ind : IndepFun (fun ω' => (e' ω', s' ω')) U' P') :
    P.map (fun ω => ((e ω, s ω), U ω)) =
      P'.map (fun ω' => ((e' ω', s' ω'), U' ω')) := by
  have hbase := LISPowerLaw.Proofs.LawTransfer.excursionSign_law_eq
    e s e' s' he he' hs hs' hes hes'
  have hPath : AEMeasurable e P := by
    exact LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (he_meas t).aemeasurable) (fun ω => (e ω).continuous)
  have hPath' : AEMeasurable e' P' := by
    exact LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (he'_meas t).aemeasurable) (fun ω' => (e' ω').continuous)
  have heA : AEMeasurable (fun ω => (e ω, s ω)) P := by
    exact hPath.prodMk hs.aemeasurable
  have he'A : AEMeasurable (fun ω' => (e' ω', s' ω')) P' := by
    exact hPath'.prodMk hs'.aemeasurable
  exact LISPowerLaw.Proofs.LawTransfer.map_pair_eq_of_indepFun
    (fun ω => (e ω, s ω)) U (fun ω' => (e' ω', s' ω')) U'
    heA hU.aemeasurable he'A hU'.aemeasurable hUind hU'ind hbase
    (by rw [hU.map_eq, hU'.map_eq])

/-- The same joint-law transfer after viewing each continuous path as a function on the unit
interval. -/
theorem excursionSignTag_raw_law_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (U' : Ω' → I)
    (he : IsBrownianExcursion e P) (he' : IsBrownianExcursion e' P')
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he'_meas : ∀ t : I, Measurable fun ω' => e' ω' t)
    {μ : Measure (ℕ → Sign)}
    (hs : HasLaw s μ P) (hs' : HasLaw s' μ P')
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hes' : IndepFun (fun ω' t => e' ω' t) s' P')
    (hU : HasLaw U (volume : Measure I) P) (hU' : HasLaw U' (volume : Measure I) P')
    (hUind : IndepFun (fun ω => (e ω, s ω)) U P)
    (hU'ind : IndepFun (fun ω' => (e' ω', s' ω')) U' P') :
    P.map (fun ω => ((fun t => e ω t), (s ω, U ω))) =
      P'.map (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) := by
  have hLaw := excursionSignTag_law_eq e s U e' s' U' he he' he_meas he'_meas
    hs hs' hes hes' hU hU' hUind hU'ind
  have hcoe : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
    exact measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  let q : ((C(I, ℝ) × (ℕ → Sign)) × I) → (I → ℝ) × ((ℕ → Sign) × I) :=
    fun z => ((z.1.1 : I → ℝ), (z.1.2, z.2))
  have hq : Measurable q :=
    (hcoe.comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hstate : AEMeasurable (fun ω => ((e ω, s ω), U ω)) P := by
    exact ((LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (he_meas t).aemeasurable) (fun ω => (e ω).continuous)).prodMk
      hs.aemeasurable).prodMk hU.aemeasurable
  have hstate' : AEMeasurable (fun ω' => ((e' ω', s' ω'), U' ω')) P' := by
    exact ((LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (he'_meas t).aemeasurable) (fun ω' => (e' ω').continuous)).prodMk
      hs'.aemeasurable).prodMk hU'.aemeasurable
  calc
    P.map (fun ω => ((fun t => e ω t), (s ω, U ω))) =
        (P.map fun ω => ((e ω, s ω), U ω)).map q := by
          symm
          exact AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hstate
    _ = (P'.map fun ω' => ((e' ω', s' ω'), U' ω')).map q := by rw [hLaw]
    _ = P'.map (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) := by
          exact AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hstate'
/-- Equal laws of the excursion/sign/tag state give equal tagged survival probabilities at each
threshold. -/
theorem taggedSurvival_measure_eq_of_joint_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (U' : Ω' → I)
    (ε : Set.Ioi (0 : ℝ))
    (hX : AEMeasurable (fun ω => ((fun t => e ω t), (s ω, U ω))) P)
    (hX' : AEMeasurable (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) P')
    (hLaw : P.map (fun ω => ((fun t => e ω t), (s ω, U ω))) =
      P'.map (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) ) :
    P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} =
      P' {ω' | (taggedHittingTime (e' ω') (U' ω') ε : EReal) <
        taggedKillingHeight (e' ω') (s' ω') (U' ω')} := by
  obtain ⟨A, hA, htrace⟩ := LISPowerLaw.Proofs.CellMeasurability.survival_measurableSet ε
  have hEvent : {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)} =
      (fun ω => ((fun t => e ω t), (s ω, U ω))) ⁻¹' A := by
    ext ω
    exact (htrace (e ω) (s ω) (U ω)).symm
  have hEvent' : {ω' | (taggedHittingTime (e' ω') (U' ω') ε : EReal) <
      taggedKillingHeight (e' ω') (s' ω') (U' ω')} =
      (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) ⁻¹' A := by
    ext ω'
    exact (htrace (e' ω') (s' ω') (U' ω')).symm
  calc
    P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} =
        P.map (fun ω => ((fun t => e ω t), (s ω, U ω))) A := by
          rw [hEvent]
          rw [Measure.map_apply_of_aemeasurable hX hA]
    _ = P'.map (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) A := by rw [hLaw]
    _ = P' {ω' | (taggedHittingTime (e' ω') (U' ω') ε : EReal) <
        taggedKillingHeight (e' ω') (s' ω') (U' ω')} := by
          rw [hEvent', Measure.map_apply_of_aemeasurable hX' hA]

/-- Tagged survival probabilities agree in any two admissible settings with the same parameter.
This is the probability-space transfer needed to use one constant for the whole model class. -/
theorem taggedSurvival_measure_eq_of_same_parameter
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (U' : Ω' → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he'_meas : ∀ t : I, Measurable fun ω' => e' ω' t)
    (he : IsBrownianExcursion e P) (he' : IsBrownianExcursion e' P')
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P')
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hes' : IndepFun (fun ω' t => e' ω' t) s' P')
    (hU : HasLaw U (volume : Measure I) P) (hU' : HasLaw U' (volume : Measure I) P')
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (hU'ind : IndepFun U' (fun ω' => ((fun t => e' ω' t), s' ω')) P')
    (ε : Set.Ioi (0 : ℝ)) :
    P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} =
      P' {ω' | (taggedHittingTime (e' ω') (U' ω') ε : EReal) <
        taggedKillingHeight (e' ω') (s' ω') (U' ω')} := by
  have hUindC : IndepFun (fun ω => (e ω, s ω)) U P := by
    change Indep ((inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap
        (fun ω => (e ω, s ω))) ((inferInstance : MeasurableSpace I).comap U) P
    rw [LISPowerLaw.Proofs.LawTransfer.comap_excursionSign_eq_raw]
    exact hUind.symm
  have hU'indC : IndepFun (fun ω' => (e' ω', s' ω')) U' P' := by
    change Indep ((inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap
        (fun ω' => (e' ω', s' ω'))) ((inferInstance : MeasurableSpace I).comap U') P'
    rw [LISPowerLaw.Proofs.LawTransfer.comap_excursionSign_eq_raw]
    exact hU'ind.symm
  have hLaw := excursionSignTag_raw_law_eq e s U e' s' U' he he' he_meas he'_meas
    hs hs' hes hes' hU hU' hUindC hU'indC
  have hX : AEMeasurable (fun ω => ((fun t => e ω t), (s ω, U ω))) P := by
    rcases he with ⟨_, _, _, _, _, _, _, _, heRaw, _, _⟩
    exact heRaw.prodMk
      (hs.aemeasurable.prodMk hU.aemeasurable)
  have hX' : AEMeasurable (fun ω' => ((fun t => e' ω' t), (s' ω', U' ω'))) P' := by
    rcases he' with ⟨_, _, _, _, _, _, _, _, heRaw', _, _⟩
    exact heRaw'.prodMk
      (hs'.aemeasurable.prodMk hU'.aemeasurable)
  exact taggedSurvival_measure_eq_of_joint_law P P' e s U e' s' U' ε hX hX' hLaw

end LISPowerLaw.Proofs.Paper.Asymptotics

end
