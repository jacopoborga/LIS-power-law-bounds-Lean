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
public import LISPowerLaw.Frozen.T31_existsUnique_lambdaLower
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.T33_existsUnique_kappaStar
public import LISPowerLaw.Frozen.D37_lambdaLower
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Frozen.T49_prop_lwbound
public import LISPowerLaw.Frozen.T50_prop_upbound
public import LISPowerLaw.Frozen.T51_betaStar_lt_one
public import LISPowerLaw.Frozen.T52_alphaStar_gt_half
public import LISPowerLaw.Frozen.T53_alphaStar_le_betaStar
public import LISPowerLaw.Frozen.T54_perm_whp_assembly

/-! Provider of `LISPowerLaw.thm_upper_lower_perm` (frozen in `LISPowerLaw/Frozen/T46_thm_upper_lower_perm.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw.Gates

/-- Provider: the assembly from the gates. -/
theorem thm_upper_lower_perm (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    (1 / 2 < alphaStar ⟨p, hp0, hp1⟩ ∧ alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩ ∧
      betaStar ⟨p, hp0, hp1⟩ < 1) ∧
    ∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ∧
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  have hl := LISPowerLaw.Gates.prop_lwbound p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM hZ_meas hZ
  have hu := LISPowerLaw.Gates.prop_upbound p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM hZ_meas hZ
  exact LISPowerLaw.Gates.perm_whp_assembly p hp0 hp1 P Z hl hu (LISPowerLaw.Gates.alphaStar_gt_half p hp0 hp1)
    (LISPowerLaw.Gates.alphaStar_le_betaStar p hp0 hp1 P Z hl hu) (LISPowerLaw.Gates.betaStar_lt_one p hp0 hp1)

end LISPowerLaw.Impl

end
