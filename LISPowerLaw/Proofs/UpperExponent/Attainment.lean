module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Proofs.Exponents.Positive
public import LISPowerLaw.Proofs.KappaStar.Gamma
public import LISPowerLaw.Proofs.UpperExponent.Sequence
public import LISPowerLaw.Proofs.UpperExponent.Compactness
public import LISPowerLaw.Proofs.UpperExponent.InnerUpperSemicont

/-!
Proof plan for Lemma 5.3: choose a maximizing sequence for the nested supremum;
use positivity of `lambdaUpper` to keep δ away from zero and the parameters away
from the β endpoints; rule out β → 0 and δ → ∞ using the implicit equation for
`kappaStar`; then extract an interior convergent subsequence and pass to the
limit using continuity in the parameters. The proof is complete (its import closure
has no `sorry`; seal audit 2026-12-19) and provides the frozen gate T129.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open Filter LISPowerLaw Topology

/-- The supremum defining `lambdaUpper` is attained at interior parameters. -/
theorem sup_delta_beta_attained (p : Set.Ioo (0 : ℝ) 1) :
    ∃ β : Set.Ioo (0 : ℝ) (Real.log 2), ∃ δ : Set.Ioi (0 : ℝ),
      lambdaUpper p = min ((β : ℝ) * δ)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
          kappaStar p γ (expNeg β)) := by
  obtain ⟨βseq, δseq, hmax⟩ := exists_maximizingSequence p
  obtain ⟨βlim, δlim, φ, hφ, hβ, hδ, hmaxφ⟩ :=
    exists_interior_subseq_of_maximizing p βseq δseq hmax
  have hinner := lambdaUpper_le_inner_at_limit p (fun n => βseq (φ n))
    (fun n => δseq (φ n)) βlim δlim hβ hδ hmaxφ
  have hprod : Tendsto (fun n => (βseq (φ n) : ℝ) * δseq (φ n)) atTop
      (𝓝 ((βlim : ℝ) * δlim)) := by
    exact hβ.mul hδ
  have hprodLower : lambdaUpper p ≤ (βlim : ℝ) * δlim :=
    le_of_tendsto_of_tendsto hmaxφ hprod
      (Filter.Eventually.of_forall fun n => min_le_left _ _)
  have hcandidate : lambdaUpper p ≤ min ((βlim : ℝ) * δlim)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δlim +
        kappaStar p γ (expNeg βlim)) := le_min hprodLower hinner
  have hupper : min ((βlim : ℝ) * δlim)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δlim +
        kappaStar p γ (expNeg βlim)) ≤ lambdaUpper p := by
    rw [lambdaUpper]
    exact (le_ciSup (lambdaUpper_outer_bddAbove p βlim) δlim).trans
      (le_ciSup (lambdaUpper_bddAbove p) βlim)
  exact ⟨βlim, δlim, le_antisymm hcandidate hupper⟩

end LISPowerLaw.Proofs.UpperExponent

end
