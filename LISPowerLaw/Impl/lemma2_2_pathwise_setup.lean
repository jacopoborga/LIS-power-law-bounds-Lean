module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D37_lambdaLower
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Proofs.Lemma22.Versions
public import LISPowerLaw.Proofs.Lemma22.ConditionalSample

/-! Provider of `LISPowerLaw.Gates.lemma2_2_pathwise_setup` (frozen in `LISPowerLaw/Frozen/T55_lemma2_2_pathwise_setup.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

namespace LISPowerLaw.Impl

/-!
Proof plan:
1. Replace the a.e.-measurable sign and uniform sequence by measurable versions, preserving
   their laws and independence.
2. Apply the measurable conditional-sampling construction to those versions.
3. The remaining input is the REG R4 full-measure path property, used to show `sepPermuton` is
   a permuton; this input is not yet exported in the shared tree.
-/
theorem lemma2_2_pathwise_setup (q : I) (_hq0 : 0 < (q : ℝ)) (_hq1 : (q : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (_he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus q) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (_hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    ∃ (M' : Ω → ProbabilityMeasure (I × I)) (Z' : ℕ → Ω → I × I),
      Measurable[_, borel _] M' ∧
      (∀ᵐ ω ∂P, (M' ω : Measure (I × I)) = sepPermuton (e ω) (s ω)) ∧
      (∀ i, Measurable (Z' i)) ∧
      (∀ i, Z' i =ᵐ[P] fun ω => (U i ω, excPsi (e ω) (s ω) (U i ω))) ∧
      IsCondIIDSample P M' Z' := by
  have heC : Measurable e := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hIndC := LISPowerLaw.Proofs.Lemma22.indepContinuousPath_of_indepEvaluations e s
    (fun ω i => U i ω) hU_ind
  obtain ⟨s', Useq', hs'meas, hUseq'meas, hseq, hUseq, hs', hUseqLaw, hInd'⟩ :=
    LISPowerLaw.Proofs.Lemma22.measurableVersions_of_hasLaw hs hU hIndC
  let U' : ℕ → Ω → I := fun i ω => Useq' ω i
  have hU'meas : Measurable (fun ω i => U' i ω) := by
    change Measurable Useq'
    exact hUseq'meas
  have hU'law : HasLaw (fun ω i => U' i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P := hUseqLaw
  obtain ⟨M', Z', hM'meas, hM'eq, hZ'meas, hZ'eq, hcond⟩ :=
    LISPowerLaw.Proofs.Lemma22.conditionalSample_of_measurable e s' U'
      heC hs'meas hU'meas hU'law hInd'
  refine ⟨M', Z', hM'meas, ?_, hZ'meas, ?_, hcond⟩
  · filter_upwards [hseq] with ω hω
    rw [hM'eq ω]
    congr 1
    exact hω.symm
  · intro i
    filter_upwards [hseq, hUseq] with ω hsω hUω
    have hi : U i ω = U' i ω := by
      exact congrFun hUω i
    simp [hZ'eq i, U', hi, hsω]

end LISPowerLaw.Impl

end
