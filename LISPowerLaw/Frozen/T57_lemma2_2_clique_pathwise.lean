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
public import LISPowerLaw.Impl.lemma2_2_clique_pathwise

/-! Frozen anchor `LISPowerLaw.Gates.lemma2_2_clique_pathwise`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Gates

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/--
Graph node `lem:perm_to_graph#sampling_coupling`; source L724–735, L414–419; consumer
`thm:upper_lower_graphons` (T47 example below). With exactly the T47 binders: for each `n`, almost
surely the clique number of `Graph(W_p, n)` equals the LIS of the permutation induced by
`(Uᵢ, excPsi(e,s,Uᵢ))`, `i < n`. Convention check (r3): on the full-measure event where the `Uᵢ`
are distinct regular points and each `min_{[Uᵢ,Uⱼ]} e` is reached at a unique interior strict
local minimum, D24 makes `i ~ j` iff that minimum has sign `plus`; by D16 (`MinBetween x y plus`
for `x < y`) this is `Uᵢ ◁ Uⱼ` for `Uᵢ < Uⱼ`, hence `excPsi Uᵢ < excPsi Uⱼ` a.s., an INCREASING
pair of `inducedPerm` (D05: `σ(k)` is the `y`-rank of the `k`-th point in `x`-order). So cliques
are increasing subsequences: LIS, not the decreasing statistic. `hU` and `he` are needed (r2 had
neither: with `e` constant no point is regular, the graph is complete, and the LIS is that of the
`x`-order of the indices). Estimate M.
-/
theorem lemma2_2_clique_pathwise (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    ∀ n, ∀ᵐ ω ∂P,
      ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) =
        (permLIS (inducedPerm fun i : Fin n =>
          (U i ω, excPsi (e ω) (s ω) (U i ω))) : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.lemma2_2_clique_pathwise p hp0 hp1 P e s U he_meas he hs hU hes hU_ind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Gates

end
-- FROZEN_ANCHOR_SUFFIX_END
