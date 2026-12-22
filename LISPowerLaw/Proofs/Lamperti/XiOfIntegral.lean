module

public import LISPowerLaw.Proofs.Lamperti.TotalArea

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

theorem lintegral_exp_xiOf (hF : IsLampertiPath F H) :
    ∫⁻ u, (if xiOf F u = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(xiOf F u).toReal / 2)))
      ∂lebesgueNNRealM = ENNReal.ofReal H := by
  simpa [xiOfDensity] using xiOfDensity_lintegral_univ hF

end LISPowerLaw.Proofs.Lamperti

end
