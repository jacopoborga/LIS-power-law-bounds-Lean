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
public import LISPowerLaw.Impl.thm_upper_lower_perm

/-! Frozen anchor `LISPowerLaw.thm_upper_lower_perm`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- **Theorem 1.1** (`thm:upper_lower_perm`, L322–331), with the explicit `α_*`, `β^*` of
Remark 1.2. The probability space carries a signed excursion `(e, s, p)` (L253), the Brownian
separable permuton `M = μ_p` built from it (L272–274), and points `Z i` that are i.i.d. with law
`M` conditionally on `M` (L306–309); `σ_n = Perm(μ_p, n) = inducedPerm (Z 0, …, Z (n-1))`. One
sequence `Z` serves every `n`: for each `n` the first `n` points have the law of the source's
`n`-point sample. "With probability tending to one" is stated as: the (outer) probability of the
complement tends to `0`. -/
theorem thm_upper_lower_perm (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    (1 / 2 < alphaStar ⟨p, hp0, hp1⟩ ∧ alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩ ∧
      betaStar ⟨p, hp0, hp1⟩ < 1) ∧
    ∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ∧
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.thm_upper_lower_perm p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM hZ_meas hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw

end
-- FROZEN_ANCHOR_SUFFIX_END
