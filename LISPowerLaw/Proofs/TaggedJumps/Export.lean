module

public import LISPowerLaw.Frozen.D96_markedJumpSum
public import LISPowerLaw.Frozen.D92_IsPoissonRandomMeasure
public import LISPowerLaw.Proofs.TaggedJumps.T120SumPart
public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

set_option linter.unusedVariables false in
/-- **Selection embedding: marked jumps** (Lévy–Itô for `ξ` plus independent sign marks).
NODES `eq:Lambda_S#chi_xibar_def` L892–894, `eq:Lambda_S#chi_law_and_fbar_representation` L892–894,
`eq:xiK_decomposition#independent_split` L905–909. SOURCE L874–914.
(i) `ξ` is the sum of its marked jump sizes (zero drift); (ii) the marked jumps form a Poisson
random measure with intensity `Leb ⊗ Λ ⊗ Ber(p)` (marks `⊕` with probability `p`).
CONSUMERS the gates below; `prop:second_step2#joint_levy_structure` L1735–1756;
`sec-strategy_upper_bound#tau_balance_equivalence` L1524 (Poisson count of `⊖`-jumps with sizes in
`(r₀,r₁)`); `clm:clm3#positive-sign-choice` L1236–1241 (i.i.d. signs at retained jumps). SIZE L. -/
theorem taggedMarkedJumps_poisson
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    (∀ᵐ ω ∂P, ∀ u : ℝ≥0, taggedLampertiXi (e ω) (U ω) u =
      ((markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ u : ℝ≥0∞) : EReal)) ∧
    IsPoissonRandomMeasure (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P
      (lebesgueNNReal.prod (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))) := by
  clear hp0 hp1
  exact ⟨taggedLampertiXi_eq_markedJumpSum_ae P e s U he_meas he hU hU_ind,
    taggedMarkedJumpMeasure_isPoissonRandomMeasure P p e s U he_meas he hs hes hU hU_ind⟩

end LISPowerLaw.Proofs.TaggedJumps

end
