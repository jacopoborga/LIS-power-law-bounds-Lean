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
public import LISPowerLaw.Frozen.S88_taggedLampertiClock_set_nonempty
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.S90_taggedLampertiXi_absorbed
public import LISPowerLaw.Frozen.D91_IsSubordinatorWithLevyMeasure
public import LISPowerLaw.Frozen.D92_IsPoissonRandomMeasure
public import LISPowerLaw.Frozen.D93_itoMeasurePos
public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure
public import LISPowerLaw.Frozen.S95_taggedMarkedJumpMeasure_clock_ne_top
public import LISPowerLaw.Frozen.D96_markedJumpSum
public import LISPowerLaw.Frozen.D97_markedFirstTime
public import LISPowerLaw.Frozen.D98_cellSignRelation
public import LISPowerLaw.Frozen.S99_subExcursion_zero_one
public import LISPowerLaw.Frozen.D100_cellChild
public import LISPowerLaw.Frozen.D101_branchingPast

/-! Frozen support `LISPowerLaw.minSign_splitCellWitness` (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- A signed local minimum supplies a local-minimum witness for the source split cell. -/
theorem minSign_splitCellWitness (e : C(I, ℝ)) (s : ℕ → Sign) (m : I) (sg : Sign)
    (hm : m ∈ Set.Ioo (0 : I) 1) (hsg : MinSign e s m sg) :
    m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → e m ≤ e x := by
  rcases hsg with ⟨j, hj, _, _⟩
  let a : ℝ := (ratInterval j).1
  let b : ℝ := (ratInterval j).2
  have ha : a < (m : ℝ) := by exact_mod_cast hj.1
  have hb : (m : ℝ) < b := by exact_mod_cast hj.2.1
  refine ⟨hm, ⟨min ((m : ℝ) - a) (b - (m : ℝ)) / 2, ?_, ?_⟩⟩
  · have h1 : 0 < (m : ℝ) - a := by linarith
    have h2 : 0 < b - (m : ℝ) := by linarith
    positivity
  · intro x hx
    rcases abs_lt.mp hx with ⟨hxlo, hxhi⟩
    have hleft : a ≤ (x : ℝ) := by
      dsimp [a] at ha ⊢
      have hmin := min_le_left ((m : ℝ) - a) (b - (m : ℝ))
      dsimp [a] at hmin
      nlinarith
    have hright : (x : ℝ) ≤ b := by
      dsimp [b] at hb ⊢
      have hmin := min_le_right ((m : ℝ) - a) (b - (m : ℝ))
      dsimp [b] at hmin
      nlinarith
    by_cases hxm : x = m
    · simp [hxm]
    · exact le_of_lt (hj.2.2 x hleft hright hxm)


end LISPowerLaw

end
