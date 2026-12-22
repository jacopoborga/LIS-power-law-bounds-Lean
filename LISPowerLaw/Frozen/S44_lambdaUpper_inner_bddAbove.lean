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

/-! Frozen support `LISPowerLaw.lambdaUpper_inner_bddAbove` ... (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Faithfulness lemma: the inner family of `λ^*(p)` is bounded above (by `1/2`). -/
theorem lambdaUpper_inner_bddAbove (p : Set.Ioo (0 : ℝ) 1) (β : Set.Ioo (0 : ℝ) (Real.log 2))
    (δ : Set.Ioi (0 : ℝ)) :
    BddAbove (Set.range fun γ : Set.Iio (0 : ℝ) => (γ : ℝ) * δ + kappaStar p γ (expNeg β)) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨γ, rfl⟩
  obtain ⟨⟨-, hk⟩, -⟩ := kappaStar_spec p γ (expNeg β)
  have : (γ : ℝ) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg γ.2.le (le_of_lt δ.2)
  linarith

/-- Faithfulness lemma: the outer family of `λ^*(p)` is bounded above (by `1/2`). -/
theorem lambdaUpper_outer_bddAbove (p : Set.Ioo (0 : ℝ) 1) (β : Set.Ioo (0 : ℝ) (Real.log 2)) :
    BddAbove (Set.range fun δ : Set.Ioi (0 : ℝ) =>
      min ((β : ℝ) * δ) (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar p γ (expNeg β))) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨δ, rfl⟩
  refine (min_le_right _ _).trans ?_
  have : Nonempty (Set.Iio (0 : ℝ)) := ⟨⟨-1, by norm_num⟩⟩
  refine ciSup_le fun γ => ?_
  obtain ⟨⟨-, hk⟩, -⟩ := kappaStar_spec p γ (expNeg β)
  have : (γ : ℝ) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg γ.2.le (le_of_lt δ.2)
  linarith

/-- Faithfulness lemma: the outermost family of `λ^*(p)` (over `β`) is bounded above (by `1/2`). -/
theorem lambdaUpper_bddAbove (p : Set.Ioo (0 : ℝ) 1) :
    BddAbove (Set.range fun β : Set.Ioo (0 : ℝ) (Real.log 2) =>
      ⨆ δ : Set.Ioi (0 : ℝ),
        min ((β : ℝ) * δ) (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar p γ (expNeg β))) := by
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨β, rfl⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, by norm_num⟩⟩
  refine ciSup_le fun δ => ?_
  refine (min_le_right _ _).trans ?_
  have : Nonempty (Set.Iio (0 : ℝ)) := ⟨⟨-1, by norm_num⟩⟩
  refine ciSup_le fun γ => ?_
  obtain ⟨⟨-, hk⟩, -⟩ := kappaStar_spec p γ (expNeg β)
  have : (γ : ℝ) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg γ.2.le (le_of_lt δ.2)
  linarith


end LISPowerLaw

end
