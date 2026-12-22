module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton

/-! Frozen anchor `LISPowerLaw.IsCondIIDSample`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `Z` is, conditionally on the random probability measure `M`, an i.i.d. sequence with law `M`
(L306–309, L723: "conditioning on `μ_p`, sample `n` independent points with distribution `μ_p`"),
stated through all finite-dimensional marginals. `σ(M)` is taken for the Borel σ-algebra of the
weak topology on `ProbabilityMeasure (I × I)`. -/
def IsCondIIDSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I) : Prop :=
  ∀ (n : ℕ) (A : Set (Fin n → I × I)), MeasurableSet A →
    ∀ B : Set (ProbabilityMeasure (I × I)), MeasurableSet[borel _] B →
      P {ω | M ω ∈ B ∧ (fun i : Fin n => Z i ω) ∈ A} =
        ∫⁻ ω in M ⁻¹' B, Measure.pi (fun _ : Fin n => ((M ω : Measure (I × I)))) A ∂P

end LISPowerLaw

end
