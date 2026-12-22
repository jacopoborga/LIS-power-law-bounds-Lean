module

public import Mathlib

import LISPowerLaw.Proofs.Brownian.KCGrid
import LISPowerLaw.Proofs.Brownian.KCMarkov
import LISPowerLaw.Proofs.Brownian.KCBorelCantelli
import LISPowerLaw.Proofs.Brownian.KCSeries
import LISPowerLaw.Proofs.Brownian.KCMeasurability
import LISPowerLaw.Proofs.Brownian.KCModification
import LISPowerLaw.Proofs.Brownian.KCChaining
import LISPowerLaw.Proofs.Brownian.KCExtension
import LISPowerLaw.Proofs.Brownian.KCGoodSet

/-! Provider of `LISPowerLaw.Gates.gate_kolmogorov_chentsov_nnreal` (frozen in `LISPowerLaw/Frozen/T197_gate_kolmogorov_chentsov_nnreal.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

/-!
Proof plan for T197:
1. Establish the bounded dyadic grid's density and countability (Grid.lean), then the increment
   tail estimate by Markov's inequality (Markov.lean).
2. Sum the level/grid tail bounds using geometric dyadic decay (Series.lean), then apply
   Borel--Cantelli simultaneously on every integer horizon (BorelCantelli.lean).
3. Prove the deterministic dyadic chaining estimate, yielding uniformly continuous paths on each
   bounded horizon; a Hölder estimate implies uniform continuity by Chaining.lean.
4. Extend each good path from its dyadic points, and define the path to be zero off the measurable
   good event. The good event is measurable (GoodSet.lean), and a uniformly continuous map on a
   dense set extends continuously (Extension.lean); coordinate measurability uses Measurability.lean.
5. Show the dyadic approximants converge almost surely both to the extension and to the original
   process at each fixed time; identify the limits using Modification.lean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal
open LISPowerLaw.Proofs.Brownian

namespace LISPowerLaw.Brownian

theorem gate_kolmogorov_chentsov_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t => Y t ω) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  let γ : ℝ := ((q - 1) / p) / 2
  have hratio : 0 < (q - 1) / p := div_pos (by linarith) hX.p_pos
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hγq : γ < (q - 1) / p := by dsimp [γ]; linarith
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => gluedGoodPath (X := X) hγ ω t
  have hgood : ∀ᵐ ω ∂P, ω ∈ goodSet X γ :=
    ae_mem_goodSet_of_kolmogorov_bounds hX γ hγq
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    exact measurable_gluedGoodPath_at hX hγ t
  · intro ω
    exact continuous_gluedGoodPath hγ ω
  · intro t
    let N : ℕ := ⌈t⌉₊
    have htN : t ≤ (N : ℝ≥0) := by
      dsimp [N]
      exact Nat.le_ceil t
    let tN : Set.Icc (0 : ℝ≥0) N := ⟨t, by positivity, htN⟩
    have hYcont : ∀ ω, Continuous fun s => Y s ω :=
      fun ω => continuous_gluedGoodPath hγ ω
    have hYgrid : ∀ ω ∈ goodSet X γ, ∀ x : dyadicHorizonGrid N,
        Y x.1.1 ω = X x.1.1 ω := by
      intro ω hω x
      change gluedGoodPath (X := X) hγ ω x.1.1 = X x.1.1 ω
      simp [gluedGoodPath, hω]
      exact (Classical.choose_spec
        (goodPathExtensionExists (X := X) hγ ω)).2 hω N x
    have hae := ae_eq_of_continuous_dyadic_extension hX hq N hgood Y
      hYcont hYgrid tN
    simpa [Y, tN] using hae

end LISPowerLaw.Brownian

end
