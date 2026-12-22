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
public import LISPowerLaw.Proofs.Setup.SeparablePermutonAssembly
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima

/-! Provider of `LISPowerLaw.exists_brownianSeparablePermuton_setup` (frozen in `LISPowerLaw/Frozen/T35_exists_brownianSeparablePermuton_setup.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

/-! The conditional assembly of packet SETUP needs exactly the almost-sure unique-minimum property
of the excursion (Lemma 2.1 (a), (c)); packet REG proves it (`ae_uniqueMin_of_isBrownianExcursion`). -/
set_option linter.style.haveILetI false

theorem exists_brownianSeparablePermuton_setup (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
      (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I),
      IsProbabilityMeasure P ∧ (∀ t : I, Measurable fun ω => e ω t) ∧ IsBrownianExcursion e P ∧
      HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P ∧
      IndepFun (fun ω t => e ω t) s P ∧ Measurable[_, borel _] M ∧
      (∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω)) ∧
      (∀ᵐ ω ∂P, IsPermuton (sepPermuton (e ω) (s ω))) ∧
      (∀ i, Measurable (Z i)) ∧ IsCondIIDSample P M Z := by
  obtain ⟨Ω, mΩ, P, e, s, U, hP, he_meas, he, hsLaw, _hs, _hULaw, _hU, hes, _hU1, _hU2, hcond⟩ :=
    LISPowerLaw.Setup.exists_brownianSeparablePermuton_setup_of_aeRegular p hp0 hp1
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨M, Z, hM_meas, hM, hperm, hZ_meas, hZ⟩ :=
    hcond (LISPowerLaw.Proofs.Regularity.ae_uniqueMin_of_isBrownianExcursion he_meas he)
  exact ⟨Ω, mΩ, P, e, s, M, Z, hP, he_meas, he, hsLaw, hes, hM_meas, hM, hperm, hZ_meas, hZ⟩

end LISPowerLaw.Impl

end
