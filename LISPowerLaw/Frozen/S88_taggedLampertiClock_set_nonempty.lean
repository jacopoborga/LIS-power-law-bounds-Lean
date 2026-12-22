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
public import LISPowerLaw.Frozen.D61_excursionFragment
public import LISPowerLaw.Frozen.D62_taggedCell
public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D65_levyMeasureSelected
public import LISPowerLaw.Frozen.D66_levyMeasureKilling
public import LISPowerLaw.Frozen.D67_levyMeasureMinus
public import LISPowerLaw.Frozen.D68_levyMeasureTagged_sigmaFinite
public import LISPowerLaw.Frozen.D69_levyMeasureSelected_sigmaFinite
public import LISPowerLaw.Frozen.D70_levyMeasureKilling_sigmaFinite
public import LISPowerLaw.Frozen.D71_levyMeasureMinus_sigmaFinite
public import LISPowerLaw.Frozen.D72_lebesgueNNReal
public import LISPowerLaw.Frozen.D73_lebesgueNNReal_sigmaFinite
public import LISPowerLaw.Frozen.D74_branchingHeights
public import LISPowerLaw.Frozen.D75_taggedFragmentLengthLeft
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Frozen.D77_taggedHittingTime
public import LISPowerLaw.Frozen.S78_taggedHittingTime_set_nonempty
public import LISPowerLaw.Frozen.D79_taggedKillingHeight
public import LISPowerLaw.Frozen.D80_splitCell
public import LISPowerLaw.Frozen.D81_subExcursion
public import LISPowerLaw.Frozen.D82_lampertiTimeChange
public import LISPowerLaw.Frozen.D83_firstPassageTime
public import LISPowerLaw.Frozen.D84_firstJumpTime
public import LISPowerLaw.Frozen.D85_jumpMeasure
public import LISPowerLaw.Frozen.D86_HasStatIndepIncrements
public import LISPowerLaw.Frozen.D87_taggedLampertiClock

/-! Frozen support `LISPowerLaw.taggedLampertiClock_set_nonempty` (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- The inverse-clock height set is nonempty and bounded below, so its real `sInf` is genuine. -/
theorem taggedLampertiClock_set_nonempty (e : C(I, ℝ)) (t : I) (u : ℝ≥0) :
    {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh⟩}.Nonempty ∧
      BddBelow {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh⟩} := by
  have h0 : (0 : ℝ) ≤ max (e t) 0 + 1 := by have := le_max_right (e t) 0; linarith
  refine ⟨⟨max (e t) 0 + 1, h0, ?_⟩, ⟨0, fun h hh => hh.1⟩⟩
  have hsub : Set.Ioc (max (e t) 0) (max (e t) 0 + 1) ⊆ Set.Ioc (0 : ℝ) (max (e t) 0 + 1) :=
    Set.Ioc_subset_Ioc_left (le_max_right _ _)
  have htop : taggedLampertiClock e t ⟨max (e t) 0 + 1, h0⟩ = ⊤ := by
    refine eq_top_iff.mpr (le_trans ?_ (lintegral_mono_set hsub))
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => (⊤ : ℝ≥0∞))]
    · rw [setLIntegral_const, Real.volume_Ioc]
      simp
    · intro r hr
      have hnot : t ∉ excursionFragment e r := by
        rintro ⟨-, h⟩
        have := le_max_left (e t) 0
        linarith [hr.1]
      simp [taggedFragmentLength, taggedCell, connectedComponentIn_eq_empty hnot]
  rw [htop]
  exact ENNReal.coe_lt_top


end LISPowerLaw

end
