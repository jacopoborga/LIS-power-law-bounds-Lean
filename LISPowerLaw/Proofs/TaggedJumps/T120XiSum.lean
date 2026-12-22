module
public import LISPowerLaw.Proofs.TaggedJumps.T120JumpSum
public import LISPowerLaw.Proofs.TaggedJumps.TaggedXiFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.Lamperti
open scoped unitInterval ENNReal NNReal

/-- The ENNReal jump-sum identity is the EReal equality exported by T120. -/
theorem ae_taggedLampertiXi_eq_markedJumpSum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hX : IsSubordinatorLM
      (fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal) P levyMeasureTagged)
    (hreg : ∀ᵐ ω ∂P, Regularity.HasStrictDistinctInteriorLocalMinima (e ω))
    (hpos : ∀ᵐ ω ∂P, ∀ v : I, v ∈ Set.Ioo (0 : I) 1 → 0 < e ω v)
    (hUinterior : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, taggedLampertiXi (e ω) (U ω) u ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      taggedLampertiXi (e ω) (U ω) u =
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ u : EReal) := by
  filter_upwards [ae_taggedLampertiXi_toReal_eq_markedJumpSum P e s U hX
    hreg hpos hUinterior hfin, hpos, hUinterior, hfin] with ω hsum hp ht hf
  intro u
  have hreal := taggedLampertiXi_eq_coe_toReal (e ω) (U ω) u hp ht (hf u)
  rw [← hreal]
  have hcast := congrArg (fun z : ℝ≥0∞ => (z : EReal)) (hsum u)
  have hF := taggedFragmentLength_isLampertiPath (e ω) (U ω) hp ht
  have hxi_nonneg : 0 ≤ taggedLampertiXi (e ω) (U ω) u := by
    rw [show taggedLampertiXi (e ω) (U ω) =
      Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U ω) r) from rfl]
    exact Lamperti.xiOf_nonneg hF u
  have hr : 0 ≤ (taggedLampertiXi (e ω) (U ω) u).toReal :=
    EReal.toReal_nonneg hxi_nonneg
  simpa [max_eq_left hr] using hcast

end LISPowerLaw.Proofs.TaggedJumps

end
