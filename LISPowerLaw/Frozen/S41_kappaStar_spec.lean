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

/-! Frozen support `LISPowerLaw.kappaStar_spec` ... (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Characterization of `κ^*_{γ,r}(p)` (semantic unit with `kappaStar`). -/
theorem kappaStar_spec (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ)) (r : Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ h : 0 < kappaStar p γ r ∧ kappaStar p γ r < 1 / 2,
      PhiGamma ⟨-kappaStar p γ r, neg_lt_neg h.2⟩ -
          2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) = 0 :=
  ⟨(existsUnique_kappaStar p γ r).exists.choose.2,
    (existsUnique_kappaStar p γ r).exists.choose_spec⟩

/-- Uniqueness half of the characterization of `κ^*_{γ,r}(p)`. -/
theorem kappaStar_unique (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ)) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (k : ℝ) (hk : 0 < k ∧ k < 1 / 2)
    (h : PhiGamma ⟨-k, neg_lt_neg hk.2⟩ -
          2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) = 0) :
    k = kappaStar p γ r := by
  have := (existsUnique_kappaStar p γ r).unique (y₁ := ⟨k, hk⟩) h
    (existsUnique_kappaStar p γ r).exists.choose_spec
  exact congrArg Subtype.val this


end LISPowerLaw

end
