module

public import LISPowerLaw.Proofs.Brownian.PreBrownian
public import LISPowerLaw.Proofs.Brownian.BrownianMoment
public import LISPowerLaw.Proofs.Brownian.KolmogorovChentsov

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Brownian

/-- A continuous version of a standard Brownian motion exists on a probability space. -/
theorem exists_isBrownianReal_continuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
      (∀ t, Measurable (W t)) ∧ (∀ ω, Continuous fun t => W t ω) ∧
      IsBrownianReal W P := by
  obtain ⟨Ω, mΩ, P, X, hP, hXm, hX⟩ :=
    LISPowerLaw.Brownian.gate_exists_preBrownianReal
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  have hK : IsKolmogorovProcess X P 4 2 3 :=
    LISPowerLaw.Brownian.gate_isKolmogorovProcess_of_isPreBrownianReal hX hXm
  obtain ⟨Y, hYm, hYc, hmod⟩ :=
    LISPowerLaw.Brownian.gate_kolmogorov_chentsov_nnreal hK (by norm_num)
  have hYpre : IsPreBrownianReal Y P := hX.congr fun t => hmod t |>.symm
  refine ⟨Ω, mΩ, P, Y, hP, hYm, hYc, ?_⟩
  exact { toIsPreBrownianReal := hYpre, cont := Filter.Eventually.of_forall hYc }

end LISPowerLaw.Brownian

end
