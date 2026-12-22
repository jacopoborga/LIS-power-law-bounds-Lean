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
public import LISPowerLaw.Impl.exists_brownianSeparablePermuton_setup

/-! Frozen anchor `LISPowerLaw.exists_brownianSeparablePermuton_setup`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Non-vacuity of Theorem 1.1's setting: for `p ∈ (0,1)` some probability space carries all the
data and hypotheses of `thm_upper_lower_perm`, and the Brownian separable permuton is a.s. a
permuton (L271–275: "`μ_p` is a random permuton"). -/
theorem exists_brownianSeparablePermuton_setup (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
      (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I),
      IsProbabilityMeasure P ∧ (∀ t : I, Measurable fun ω => e ω t) ∧ IsBrownianExcursion e P ∧
      HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P ∧
      IndepFun (fun ω t => e ω t) s P ∧ Measurable[_, borel _] M ∧
      (∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω)) ∧
      (∀ᵐ ω ∂P, IsPermuton (sepPermuton (e ω) (s ω))) ∧
      (∀ i, Measurable (Z i)) ∧ IsCondIIDSample P M Z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.exists_brownianSeparablePermuton_setup p hp0 hp1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw

end
-- FROZEN_ANCHOR_SUFFIX_END
