module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelActive
public import LISPowerLaw.Proofs.TagBranching.StoppedRationalHit

/-! Recover the live Vervaat child length and tag from the two bridge-level hit durations. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- If a continuous bridge has a unique minimum, distinct first and last hits of a positive
barrier force that minimum strictly below the barrier. -/
theorem bridgeLevel_hits_strict_min_of_unique_minimum {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f) :
    f (firstArgmin f) < -y := by
  obtain ⟨s, t, hs, ht, hst⟩ := (fwdHit_lt_bwdHit_iff_two_hits).mp hgap
  have hmin : f (firstArgmin f) ≤ -y := (firstArgmin_spec f s).trans hs
  by_contra hnot
  have hEq : f (firstArgmin f) = -y := le_antisymm hmin (le_of_not_gt hnot)
  have hsEq : f s = f (firstArgmin f) := by
    apply le_antisymm
    · rw [hEq]
      exact hs
    · exact firstArgmin_spec f s
  have htEq : f t = f (firstArgmin f) := by
    apply le_antisymm
    · rw [hEq]
      exact ht
    · exact firstArgmin_spec f t
  have hsmin : ∀ u : I, f s ≤ f u := by
    intro u
    rw [hsEq]
    exact firstArgmin_spec f u
  have htmin : ∀ u : I, f t ≤ f u := by
    intro u
    rw [htEq]
    exact firstArgmin_spec f u
  have hsArg : s = firstArgmin f := hunique s hsmin
  have htArg : t = firstArgmin f := hunique t htmin
  exact (ne_of_lt hst) (hsArg.trans htArg.symm)
end LISPowerLaw.Proofs.TagBranching

end
