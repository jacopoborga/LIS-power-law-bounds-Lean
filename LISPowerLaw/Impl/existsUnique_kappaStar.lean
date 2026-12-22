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
public import LISPowerLaw.Proofs.KappaStar.Gamma

@[expose] public section

namespace LISPowerLaw.Impl

open LISPowerLaw
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Proof plan: establish the negative sign and continuity of `PhiGamma` on
`(-1/2, 0)`, prove strict monotonicity from log-convexity of Gamma, and establish
the endpoint limits 0 and `-∞`. Since the displayed coefficient is negative,
the intermediate value theorem gives existence and strict monotonicity gives
uniqueness. Finally transport the root `q` to `κ = -q`. -/
theorem existsUnique_kappaStar (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1) :
    ∃! k : Set.Ioo (0 : ℝ) (1 / 2),
      PhiGamma ⟨-(k : ℝ), neg_lt_neg k.2.2⟩ -
          2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) = 0 := by
  let c : ℝ := 2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
    ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1)
  have hc : c < 0 := by
    dsimp [c]
    exact LISPowerLaw.kappaCoefficient_neg p γ r
  obtain ⟨q₀, hq₀, hq₀_unique⟩ := LISPowerLaw.existsUnique_phiGamma_eq c hc
  have hq₀_half : -(1 / 2 : ℝ) < (q₀ : ℝ) := q₀.2.1
  have hq₀_zero : (q₀ : ℝ) < 0 := q₀.2.2
  let k₀ : Set.Ioo (0 : ℝ) (1 / 2) := ⟨-(q₀ : ℝ), by constructor <;> linarith⟩
  refine ⟨k₀, ?_, ?_⟩
  · change PhiGamma ⟨-((k₀ : ℝ)), neg_lt_neg k₀.2.2⟩ - c = 0
    have hroot : PhiGamma ⟨-((k₀ : ℝ)), neg_lt_neg k₀.2.2⟩ = c := by
      simpa [k₀] using hq₀
    linarith
  · intro k hk
    have hqmem : (-(k : ℝ)) ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 := by
      constructor
      · linarith [k.2.2]
      · linarith [k.2.1]
    let q : Set.Ioo (-(1 / 2 : ℝ)) 0 := ⟨-(k : ℝ), hqmem⟩
    have hqroot : PhiGamma ⟨(q : ℝ), q.2.1⟩ = c := by
      have hsub : PhiGamma ⟨-(k : ℝ), neg_lt_neg k.2.2⟩ - c = 0 := by
        simpa [c] using hk
      have hEq : PhiGamma ⟨-(k : ℝ), neg_lt_neg k.2.2⟩ = c := sub_eq_zero.mp hsub
      simpa [q] using hEq
    have hqeq := hq₀_unique q hqroot
    apply Subtype.ext
    have hval := congrArg Subtype.val hqeq
    change (k : ℝ) = -((q₀ : ℝ))
    dsimp [q] at hval
    linarith

end LISPowerLaw.Impl

end

/-! Provider of `LISPowerLaw.existsUnique_kappaStar` (frozen in `LISPowerLaw/Frozen/T33_existsUnique_kappaStar.lean`). Proof work goes here; this module must
never import the frozen anchor. -/
