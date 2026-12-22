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
public import LISPowerLaw.Frozen.T36_exists_brownianCographon_setup
public import LISPowerLaw.Frozen.T55_lemma2_2_pathwise_setup
public import LISPowerLaw.Frozen.T137_perm_law_eq
public import LISPowerLaw.Frozen.T151_sample_marginals
public import LISPowerLaw.Frozen.T152_tag_sample_split
public import LISPowerLaw.Frozen.T167_lwbound_nonzero_probability
public import LISPowerLaw.Frozen.T177_lwbound_high_probability_at_exponent
public import LISPowerLaw.Frozen.T178_prop_lwbound_zero_one_supremum
public import LISPowerLaw.Frozen.T179_lwbound_general_pair_boost
public import LISPowerLaw.Frozen.T180_prop_lwbound_exponent_upgrade

/-! Provider of `LISPowerLaw.Gates.prop_lwbound` (frozen in `LISPowerLaw/Frozen/T49_prop_lwbound.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw.Gates.W2 LISPowerLaw.Gates.W3 LISPowerLaw.Gates

/-- Provider: the assembly from the gates. -/
theorem prop_lwbound (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ α < alphaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ))}) atTop (𝓝 0) := by
  intro α hα
  -- The canonical setting (sealed T36); tag `T = U 0`, sample `V i = U (i + 1)` (L1141, L1222).
  obtain ⟨Ω', mΩ', P', e', s', U, hP', he'_meas, he', hs', hU, hes', hU_ind, -⟩ :=
    LISPowerLaw.exists_brownianCographon_setup p hp0 hp1
  obtain ⟨hV, hVind, hTV⟩ :=
    tag_sample_split P' e' s' U he'_meas hs'.aemeasurable hU hU_ind
  obtain ⟨hUi, -⟩ := sample_marginals P' e' s' U hU hU_ind
  -- Law transfer (L1141, E-16): `perm_law_eq` with the sealed T55 sample on `V`.
  obtain ⟨M', Z', hM'_meas, hM', hZ'_meas, hZ'U, hZ'⟩ :=
    LISPowerLaw.Gates.lemma2_2_pathwise_setup p hp0 hp1 P' e' s' (fun i ω => U (i + 1) ω)
      he'_meas he' hs' hV hes' hVind
  have htrans : ∀ n : ℕ,
      P {ω | ¬ ((n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ))} =
        P' {ω | ¬ ((n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n =>
          (U (i + 1) ω, excPsi (e' ω) (s' ω) (U (i + 1) ω))) : ℝ))} := by
    intro n
    refine (perm_law_eq p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM hZ_meas hZ
      P' e' s' M' Z' he'_meas he' hs' hes' hM'_meas hM' hZ'_meas hZ' n
      {π | ¬ ((n : ℝ) ^ α ≤ (permLIS π : ℝ))}).trans ?_
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_all_iff.2 fun i : Fin n => hZ'U i] with ω hω
    have hfun : (fun i : Fin n => Z' i ω) =
        fun i : Fin n => (U (i + 1) ω, excPsi (e' ω) (s' ω) (U (i + 1) ω)) := funext hω
    simp only [hfun]
  refine Tendsto.congr (fun n => (htrans n).symm) ?_
  -- `#small-zeta-reduction` (L1220): choose `0 < ζ < α_*` with `α < α_* − ζ`.
  obtain ⟨hlam, -⟩ := lambdaLower_spec ⟨p, hp0, hp1⟩
  have hα0 : 0 < alphaStar ⟨p, hp0, hp1⟩ := by
    unfold alphaStar
    linarith [hlam.2]
  obtain ⟨ζ, hζ0, hζ, hαζ⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ < alphaStar ⟨p, hp0, hp1⟩ ∧
      α < alphaStar ⟨p, hp0, hp1⟩ - ζ := by
    refine ⟨min ((alphaStar ⟨p, hp0, hp1⟩ - α) / 2) (alphaStar ⟨p, hp0, hp1⟩ / 2),
      lt_min (by linarith) (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · have := min_le_left ((alphaStar ⟨p, hp0, hp1⟩ - α) / 2) (alphaStar ⟨p, hp0, hp1⟩ / 2)
      linarith
  -- (4.7) at `ζ` (L1159–1214), the boost of every attainable pair (L1222–1323, at the tag
  -- `U 0`), the supremum argument (L1324–1327) and the exponent upgrade (L1327–1342).
  refine prop_lwbound_exponent_upgrade P'
    (fun n ω => permLIS (inducedPerm fun i : Fin n =>
      (U (i + 1) ω, excPsi (e' ω) (s' ω) (U (i + 1) ω))))
    α (alphaStar ⟨p, hp0, hp1⟩ - ζ) hαζ ?_
  exact lwbound_general_pair_boost P'
    (fun n ω => permLIS (inducedPerm fun i : Fin n =>
      (U (i + 1) ω, excPsi (e' ω) (s' ω) (U (i + 1) ω))))
    (alphaStar ⟨p, hp0, hp1⟩ - ζ)
    (lwbound_nonzero_probability p hp0 hp1 P' e' s' (fun i ω => U (i + 1) ω) he'_meas he' hs'
      hes' hV hVind ζ hζ0)
    (lwbound_high_probability_at_exponent p hp0 hp1 P' e' s' (U 0) (fun i ω => U (i + 1) ω)
      he'_meas he' hs' hes' (hUi 0).1 (hUi 0).2 hV hTV ζ hζ0 hζ)
    prop_lwbound_zero_one_supremum

end LISPowerLaw.Impl

end
