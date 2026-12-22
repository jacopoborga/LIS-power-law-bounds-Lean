module

public import LISPowerLaw.Proofs.Lamperti.PathBasics
public import LISPowerLaw.Proofs.Lamperti.AreaChange

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The cumulative transformed density recovers the Lamperti clock. -/
theorem xiOf_lamperti (hF : IsLampertiPath F H) (_hfin : ∀ u, xiOf F u ≠ ⊤)
    (h : ℝ) (hh : 0 ≤ h) (hH : h < H) :
    (⨅ u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
        ∫⁻ r in Set.Ioc (0 : ℝ) u,
          ENNReal.ofReal (Real.exp (-((fun u => (xiOf F u).toReal) r.toNNReal) / 2))},
      (u : ℝ≥0∞)) = clockOf F ⟨h, hh⟩ ∧
    F h = Real.exp (-(xiOf F (clockOf F ⟨h, hh⟩).toNNReal).toReal) := by
  refine ⟨?_, xiOf_reconstruct_path hF hh hH⟩
  apply le_antisymm
  · exact lamperti_threshold_upper_bound hF hh hH
  · exact lamperti_threshold_lower_bound hF hh hH

end LISPowerLaw.Proofs.Lamperti

end
