module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi

/-! Frozen anchor `LISPowerLaw.IsAbsorbedPositiveSelfSimilarMarkov`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Positive self-similar Markov laws on the coordinate path space (L770, L774–775).
Absorption at zero holds almost surely for each ordered pair of times. Measurability of
`x ↦ Q x B` for every measurable path event `B` makes `Q` a Markov kernel. The simple Markov
property uses the natural filtration of the coordinate process, with past `σ(ω u, u ≤ s)`
at time `s` (Revuz–Yor III (1.3), p. 81). Scaling uses the paper's signed index for positive starts. -/
def IsAbsorbedPositiveSelfSimilarMarkov (Q : ℝ≥0 → Measure (ℝ≥0 → ℝ≥0)) (α : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (Q x)) ∧
  (∀ x, ∀ᵐ ω ∂Q x, ω 0 = x) ∧
  (∀ x s t, s ≤ t → ∀ᵐ ω ∂(Q x), ω s = 0 → ω t = 0) ∧
  (∀ B, MeasurableSet B → Measurable (fun x => Q x B)) ∧
  (∀ (x s t : ℝ≥0) (A : Set (ℝ≥0 → ℝ≥0)),
    MeasurableSet[MeasurableSpace.comap (fun (ω : ℝ≥0 → ℝ≥0) (u : Set.Iic s) => ω u)
      inferInstance] A →
    ∀ B : Set ℝ≥0, MeasurableSet B →
      Q x (A ∩ {ω | ω (s + t) ∈ B}) = ∫⁻ ω in A, Q (ω s) {ω' | ω' t ∈ B} ∂Q x) ∧
  ∀ x : ℝ≥0, 0 < x → ∀ r : ℝ≥0, 0 < r →
    (Q x).map (fun ω s => r * ω (r ^ α * s)) = Q (r * x)

-- SANITY. Subtraction in ℝ≥0 truncates at zero. The lifetime from x is √x.

end LISPowerLaw

end
