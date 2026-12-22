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

/-! Provider of `LISPowerLaw.Gates.alphaStar_le_betaStar` (frozen in `LISPowerLaw/Frozen/T53_alphaStar_le_betaStar.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

/-!
Proof plan: choose `beta` and then `alpha` strictly between the two thresholds. The
two failure probabilities are eventually below one third, so
`measure_inter_pos_of_compl_small` gives a positive measure intersection. For every
`n ≥ 2`, however, `n ^ beta < n ^ alpha`, making that intersection empty.
-/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

theorem alphaStar_le_betaStar (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → I × I)
    (hl : ∀ α < alphaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ))}) atTop (𝓝 0))
    (hu : ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤
        (n : ℝ) ^ β)}) atTop (𝓝 0)) :
    alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩ := by
  by_contra hnot
  have hba : betaStar ⟨p, hp0, hp1⟩ < alphaStar ⟨p, hp0, hp1⟩ := lt_of_not_ge hnot
  obtain ⟨β, hβlo, hβhi⟩ := exists_between hba
  obtain ⟨α, hαlo, hαhi⟩ := exists_between hβhi
  let lowerEvent : ℕ → Set Ω := fun n =>
    {ω | (n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ)}
  let upperEvent : ℕ → Set Ω := fun n =>
    {ω | (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β}
  have hsmallLower : ∀ᶠ n in atTop, P (lowerEvent n)ᶜ < (1 / 3 : ENNReal) := by
    simpa only [lowerEvent, Set.compl_ofPred] using
      (LISPowerLaw.Proofs.Assembly.tendsto_ennreal_eventually_lt_one_third (hl α hαhi))
  have hsmallUpper : ∀ᶠ n in atTop, P (upperEvent n)ᶜ < (1 / 3 : ENNReal) := by
    simpa only [upperEvent, Set.compl_ofPred] using
      (LISPowerLaw.Proofs.Assembly.tendsto_ennreal_eventually_lt_one_third (hu β hβlo))
  have hnlarge : ∀ᶠ n in atTop, 2 ≤ n := eventually_ge_atTop 2
  obtain ⟨n, hsmall, hn⟩ := ((hsmallLower.and hsmallUpper).and hnlarge).exists
  rcases hsmall with ⟨hLower, hUpper⟩
  have hnreal : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have hpow : (n : ℝ) ^ β < (n : ℝ) ^ α :=
    Real.rpow_lt_rpow_of_exponent_lt hnreal hαlo
  have hinter := LISPowerLaw.Proofs.Assembly.measure_inter_pos_of_compl_small
    P (lowerEvent n) (upperEvent n) hLower hUpper
  have hempty : lowerEvent n ∩ upperEvent n = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hL, hU⟩
      exact (not_le_of_gt hpow) (hL.trans hU)
    · intro h
      exact False.elim h
  simp [hempty] at hinter

end LISPowerLaw.Impl

end
