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
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D37_lambdaLower
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Proofs.Assembly.ProbabilityBounds

/-! Provider of `LISPowerLaw.Gates.perm_whp_assembly` (frozen in `LISPowerLaw/Frozen/T54_perm_whp_assembly.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

/-! The conjunction fails on the union of its two failure events. The assembly
helper bounds that union by the sum of the input failure probabilities and
applies the squeeze theorem; the three scalar conclusions are passed through. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

theorem perm_whp_assembly (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → I × I)
    (hl : ∀ α < alphaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ))}) atTop (𝓝 0))
    (hu : ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤
        (n : ℝ) ^ β)}) atTop (𝓝 0))
    (hα : (1 / 2 : ℝ) < alphaStar ⟨p, hp0, hp1⟩)
    (hαβ : alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩)
    (hβ : betaStar ⟨p, hp0, hp1⟩ < 1) :
    (1 / 2 < alphaStar ⟨p, hp0, hp1⟩ ∧ alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩ ∧
      betaStar ⟨p, hp0, hp1⟩ < 1) ∧
    ∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ∧
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  refine ⟨⟨hα, hαβ, hβ⟩, ?_⟩
  intro α hα β hβ
  let lowerEvent : ℕ → Set Ω := fun n =>
    {ω | (n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ)}
  let upperEvent : ℕ → Set Ω := fun n =>
    {ω | (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β}
  have hUnion := LISPowerLaw.Proofs.Assembly.tendsto_measure_compl_inter_zero
    P lowerEvent upperEvent (hl α hα) (hu β hβ)
  have hUnion' : Tendsto (fun n : ℕ => P ((lowerEvent n)ᶜ ∪ (upperEvent n)ᶜ))
      atTop (𝓝 0) := by
    simpa only [Set.compl_inter] using hUnion
  have hEvents :
      (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ∧
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β)}) =
      (fun n : ℕ => P ((lowerEvent n)ᶜ ∪ (upperEvent n)ᶜ)) := by
    funext n
    congr 1
    ext ω
    simp only [lowerEvent, upperEvent, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_compl_iff]
    tauto
  rw [hEvents]
  exact hUnion'

end LISPowerLaw.Impl

end
