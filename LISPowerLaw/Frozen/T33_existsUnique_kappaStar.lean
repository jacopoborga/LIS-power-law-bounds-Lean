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
public import LISPowerLaw.Impl.existsUnique_kappaStar

/-! Frozen anchor `LISPowerLaw.existsUnique_kappaStar`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Well-definedness of `κ^*_{γ,r}(p)` (Remark 1.2, L385–390; discussion below (5.5),
L1400–1404): for `p ∈ (0,1)`, `γ < 0`, `r ∈ (1/2, 1)`, equation (1.5) has exactly one positive
solution `κ` with `-κ` in the domain `(-1/2, ∞)` of `Φ`. (L1400–1401 rewrites (1.5) as the
equivalent (5.5), `Φ(-κ) = -(1 - e^γ) Λ^⊖(-log r, -log(1 - r))`, which the uniqueness argument at
L1404 uses.) -/
theorem existsUnique_kappaStar (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1) :
    ∃! k : Set.Ioo (0 : ℝ) (1 / 2),
      PhiGamma ⟨-(k : ℝ), neg_lt_neg k.2.2⟩ -
          2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.existsUnique_kappaStar p γ r
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw

end
-- FROZEN_ANCHOR_SUFFIX_END
