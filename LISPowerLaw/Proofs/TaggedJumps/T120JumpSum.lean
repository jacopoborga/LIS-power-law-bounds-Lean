module
public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedSum
public import LISPowerLaw.Proofs.TaggedJumps.T120SubordinatorJumps

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- SUB's zero-drift jump-sum identity, transported through TJ1, gives the marked size sum. -/
theorem ae_taggedLampertiXi_toReal_eq_markedJumpSum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hX : IsSubordinatorLM
      (fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal) P levyMeasureTagged)
    (hreg : ∀ᵐ ω ∂P, Regularity.HasStrictDistinctInteriorLocalMinima (e ω))
    (hpos : ∀ᵐ ω ∂P, ∀ v : I, v ∈ Set.Ioo (0 : I) 1 → 0 < e ω v)
    (hUinterior : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, taggedLampertiXi (e ω) (U ω) u ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      ENNReal.ofReal ((taggedLampertiXi (e ω) (U ω) u).toReal) =
        markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ u := by
  have hsum := taggedPath_eq_jumpSum hX
  filter_upwards [hsum, hreg, hpos, hUinterior, hfin] with ω hωsum hωreg hωpos hωU hωfin
  intro u
  rw [taggedMarkedJumpSum_eq_pathJumpSum (e ω) (s ω) (U ω) u
    hωreg hωpos hωU hωfin]
  exact hωsum u

end LISPowerLaw.Proofs.TaggedJumps

end
