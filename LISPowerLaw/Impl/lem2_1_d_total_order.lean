module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.Lemma21.TotalOrder

/-! Provider of `LISPowerLaw.Paper.lem2_1_d_total_order` (frozen in `LISPowerLaw/Frozen/T185_lem2_1_d_total_order.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_d_total_order`. -/
theorem lem2_1_d_total_order (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P) :
    ∀ᵐ ω ∂P, IsStrictTotalOrder {t : I // IsRegularPoint (e ω) t}
      (fun x y => ExcPrec (e ω) (s ω) x y) :=

  by apply LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_d_total_order <;> assumption

end LISPowerLaw.Impl

end
