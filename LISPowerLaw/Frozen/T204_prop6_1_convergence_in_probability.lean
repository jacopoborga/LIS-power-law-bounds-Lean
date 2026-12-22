module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.prop6_1_convergence_in_probability

/-! Frozen anchor `LISPowerLaw.Paper.prop6_1_convergence_in_probability`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 6.1, L1795–1800. Convergence in probability of the ratio. -/
theorem prop6_1_convergence_in_probability (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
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
      TendstoInMeasure P
        (fun (n : ℕ) (ω : Ω) =>
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ β)
        atTop (fun _ => (0 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop6_1_convergence_in_probability p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM hZ_meas hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
