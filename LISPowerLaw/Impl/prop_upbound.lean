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
public import LISPowerLaw.Frozen.T129_sup_delta_beta_attained
public import LISPowerLaw.Frozen.T130_lambdaUpper_lt_one
public import LISPowerLaw.Frozen.T137_perm_law_eq
public import LISPowerLaw.Frozen.T138_step1_lis_index_choice
public import LISPowerLaw.Frozen.T139_lis_le_card_retained
public import LISPowerLaw.Frozen.T140_step2_short_intervals
public import LISPowerLaw.Frozen.T143_step3_total_length
public import LISPowerLaw.Frozen.T145_step4_grid_cover_count
public import LISPowerLaw.Frozen.T147_step5_grid_occupancy
public import LISPowerLaw.Frozen.T148_step6_card_retained_le
public import LISPowerLaw.Frozen.T149_step6_whp_combination
public import LISPowerLaw.Frozen.T150_limit_closure

/-! Provider of `LISPowerLaw.Gates.prop_upbound` (frozen in `LISPowerLaw/Frozen/T50_prop_upbound.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw.Gates.W3 LISPowerLaw.Gates

/-- Provider: the assembly from the gates. -/
theorem prop_upbound (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤
        (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  intro β hβ
  -- Step 0(a): the canonical setting (T36), its permuton sample (T55), and the law transfer.
  obtain ⟨Ω', mΩ', P', e', s', U, hP', he'_meas, he', hs', hU, hes', hU_ind, -⟩ :=
    LISPowerLaw.exists_brownianCographon_setup p hp0 hp1
  obtain ⟨M', Z', hM'_meas, hM', hZ'_meas, hZ'U, hZ'⟩ :=
    LISPowerLaw.Gates.lemma2_2_pathwise_setup p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes'
      hU_ind
  have htrans : ∀ n : ℕ,
      P {ω | ¬ ((permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β)} =
        P' {ω | ¬ ((permLIS (inducedPerm fun i : Fin n =>
          (U i ω, excPsi (e' ω) (s' ω) (U i ω))) : ℝ) ≤ (n : ℝ) ^ β)} := by
    intro n
    refine (perm_law_eq p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM hZ_meas hZ
      P' e' s' M' Z' he'_meas he' hs' hes' hM'_meas hM' hZ'_meas hZ' n
      {π | ¬ ((permLIS π : ℝ) ≤ (n : ℝ) ^ β)}).trans ?_
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_all_iff.2 fun i : Fin n => hZ'U i] with ω hω
    have hfun : (fun i : Fin n => Z' i ω) =
        fun i : Fin n => (U i ω, excPsi (e' ω) (s' ω) (U i ω)) := funext hω
    simp only [hfun]
  refine Tendsto.congr (fun n => (htrans n).symm) ?_
  -- Step 0(b)–(d): the parameters `(β₀, δ)` (Lemma 5.3), `r = e^{-β₀}`, and `ζ` chosen from `β`.
  obtain ⟨β₀, δ, hatt⟩ := sup_delta_beta_attained ⟨p, hp0, hp1⟩
  have hlam : lambdaUpper ⟨p, hp0, hp1⟩ < 1 := lambdaUpper_lt_one ⟨p, hp0, hp1⟩
  have hβ' : 1 - lambdaUpper ⟨p, hp0, hp1⟩ < β := hβ
  obtain ⟨ζ, hζ0, hζ1, hζβ⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧
      1 - lambdaUpper ⟨p, hp0, hp1⟩ + 3 * ζ < β := by
    refine ⟨min (1 / 4) ((β - (1 - lambdaUpper ⟨p, hp0, hp1⟩)) / 4), ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · have := min_le_right (1 / 4 : ℝ) ((β - (1 - lambdaUpper ⟨p, hp0, hp1⟩)) / 4)
      linarith
  -- Step 1: the LIS index sets `K n`.
  obtain ⟨K, hK_meas, hK⟩ :=
    step1_lis_index_choice p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes' hU_ind
  -- Steps 2–6 and the limit closure.
  refine limit_closure P'
    (fun n ω => ((permLIS (inducedPerm fun i : Fin n =>
      (U i ω, excPsi (e' ω) (s' ω) (U i ω))) : ℕ) : ℝ))
    5 (1 - lambdaUpper ⟨p, hp0, hp1⟩ + 3 * ζ) β (by norm_num) hζβ ?_
  exact step6_whp_combination P' (lambdaUpper ⟨p, hp0, hp1⟩) ζ hlam hζ0 hζ1
    (fun n ω => ((permLIS (inducedPerm fun i : Fin n =>
      (U i ω, excPsi (e' ω) (s' ω) (U i ω))) : ℕ) : ℝ))
    (fun n ω => ((Set.ncard (retainedIndices (e' ω) (s' ω) (expNeg β₀)
      (fun i : Fin n => U i ω) (K n ω) ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊) : ℕ) : ℝ))
    (fun n ω => ((Set.ncard {j : Fin n | (volume (balancedCell (e' ω) (s' ω) (expNeg β₀) (U j ω)
        ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊)).toReal < (n : ℝ) ^ (-1 + ζ)} : ℕ) :
          ℝ))
    (fun n ω => (volume (⋃ j ∈ retainedIndices (e' ω) (s' ω) (expNeg β₀)
          (fun i : Fin n => U i ω) (K n ω) ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊,
        balancedCell (e' ω) (s' ω) (expNeg β₀) (U j ω)
          ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊)).toReal)
    (fun n ω => if hn : 1 ≤ n then
        ((Set.ncard {i : ℕ |
          (gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ i ∩
          ⋃ j ∈ retainedIndices (e' ω) (s' ω) (expNeg β₀) (fun i : Fin n => U i ω) (K n ω)
              ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊,
            balancedCell (e' ω) (s' ω) (expNeg β₀) (U j ω)
              ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊).Nonempty} : ℕ) : ℝ)
      else 0)
    (fun n k ω => if hn : 1 ≤ n then
        ((Set.ncard {j : Fin n | U j ω ∈
          gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ k} : ℕ) : ℝ)
      else 0)
    (Filter.Eventually.of_forall fun n =>
      lis_le_card_retained p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes' hU_ind K hK
        (expNeg β₀) n ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊)
    (step2_short_intervals p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes' hU_ind β₀ δ hatt ζ hζ0
      hζ1)
    (step3_total_length p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes' hU_ind K hK_meas β₀ δ hatt
      ζ hζ0 hζ1)
    (Filter.eventually_atTop.2 ⟨1, fun n (hn : 1 ≤ n) => by
      simpa only [dite_eq_left hn] using
        step4_grid_cover_count p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes' hU_ind K (expNeg β₀)
          n ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊
          ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩⟩)
    ((step5_grid_occupancy ζ hζ0 hζ1 P' U hU).congr'
      (Filter.eventually_atTop.2 ⟨1, fun n (hn : 1 ≤ n) => by
        simp only [dite_eq_left hn, exists_prop_of_true hn]⟩))
    ((step6_card_retained_le p hp0 hp1 P' e' s' U he'_meas he' hs' hU hes' hU_ind K (expNeg β₀)
      δ ζ hζ0 hζ1).mp (Filter.eventually_atTop.2 ⟨1, fun n (hn : 1 ≤ n) h =>
        (h hn).mono fun ω hω => by simpa only [dite_eq_left hn] using hω⟩))

end LISPowerLaw.Impl

end
