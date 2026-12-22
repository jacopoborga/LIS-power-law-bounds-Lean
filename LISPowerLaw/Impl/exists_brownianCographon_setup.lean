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
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Proofs.Setup.JointGraphon
public import LISPowerLaw.Proofs.Setup.ExcursionProduct

/-! Provider of `LISPowerLaw.exists_brownianCographon_setup` (frozen in `LISPowerLaw/Frozen/T36_exists_brownianCographon_setup.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

/-!
Proof plan:
1. Take the sealed normalized Brownian excursion and tensor its space with independent Bernoulli
   sign and uniform sequences; preserve the excursion law by the first-coordinate projection.
2. Establish the two product independence statements and the coordinate laws in a shared setup
   helper.
3. Prove joint measurability of `cographonRel` through the joint `MinBetween` and regular-point
   sets, then use measurable sections of the hom-density predicates for graphon measurability.
-/
set_option linter.style.haveILetI false

theorem exists_brownianCographon_setup (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
      (U : ℕ → Ω → I),
      IsProbabilityMeasure P ∧ (∀ t : I, Measurable fun ω => e ω t) ∧ IsBrownianExcursion e P ∧
      HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P ∧
      HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
      IndepFun (fun ω t => e ω t) s P ∧
      IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P ∧
      Measurable fun ω => cographon (e ω) (s ω) := by
  have _hp0 := hp0
  have _hp1 := hp1
  obtain ⟨Ω, mΩ, P, e, s, U, hP, he, hBrown, hsLaw, hs, hULaw, hU, hIndES, hIndEU,
      _hIndECU⟩ :=
    LISPowerLaw.Setup.exists_signedExcursionProduct p hp0 hp1
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  have heC : Measurable (e : Ω → C(I, ℝ)) := ContinuousMap.measurable_iff_eval.mpr he
  have hgraph : Measurable fun ω : Ω => cographon (e ω) (s ω) := by
    exact LISPowerLaw.Setup.measurable_cographon.comp (heC.prodMk hs)
  exact ⟨Ω, mΩ, P, e, s, U, hP, he, hBrown, hsLaw, hULaw, hIndES, hIndEU, hgraph⟩

end LISPowerLaw.Impl

end
