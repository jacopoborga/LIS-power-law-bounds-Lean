module

public import LISPowerLaw.Proofs.Setup.W3Perm.Main

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Setup

open LISPowerLaw

theorem isPermuton_sepPermuton_of_ae_regular (f : I → ℝ) (s : ℕ → Sign)
    (hreg : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧ ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u) :
    IsPermuton (sepPermuton f s) :=
  LISPowerLaw.Setup.W3Perm.isPermuton_sepPermuton_of_ae_regular f s hreg

end LISPowerLaw.Setup

end
