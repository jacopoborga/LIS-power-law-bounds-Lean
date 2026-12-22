module

public import LISPowerLaw.Frozen.D98_cellSignRelation
public import LISPowerLaw.Frozen.S99_subExcursion_zero_one
public import LISPowerLaw.Frozen.D100_cellChild
public import LISPowerLaw.Frozen.D101_branchingPast
public import LISPowerLaw.Frozen.S102_minSign_splitCellWitness
public import LISPowerLaw.Frozen.D103_IsDiscardingRule
public import LISPowerLaw.Frozen.D104_balancedNegHeights
public import LISPowerLaw.Frozen.D105_nthBalancedNegHeight
public import LISPowerLaw.Frozen.D106_NotDiscardedUpTo
public import LISPowerLaw.Frozen.D107_balancedCell
public import LISPowerLaw.Frozen.D108_discardRuleOf
public import LISPowerLaw.Frozen.D109_retainedIndices
public import LISPowerLaw.Frozen.D110_gridCell
public import LISPowerLaw.Frozen.D111_positiveSplitHeight
public import LISPowerLaw.Frozen.D112_positiveSplitTagPiece
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D114_permLISOn
public import LISPowerLaw.Proofs.CellMeasurability.Trace
public import LISPowerLaw.Proofs.CellMeasurability.HittingTime
public import LISPowerLaw.Proofs.CellMeasurability.KillingHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

attribute [local irreducible] LISPowerLaw.taggedHittingTime LISPowerLaw.taggedKillingHeight

theorem survival_measurableSet :
    ∀ ε : Set.Ioi (0 : ℝ), ∃ A : Set ((I → ℝ) × (ℕ → Sign) × I), MeasurableSet A ∧
      ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t : I),
        (((f : I → ℝ), w, t) ∈ A ↔
          (taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t) := by
  intro ε
  let B : Set (C(I, ℝ) × (ℕ → Sign) × I) := {z |
    (taggedHittingTime z.1 z.2.2 ε : EReal) <
      taggedKillingHeight z.1 z.2.1 z.2.2}
  have hhit : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      taggedHittingTime z.1 z.2.2 ε :=
    (measurable_taggedHittingTime ε).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hkill : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      taggedKillingHeight z.1 z.2.1 z.2.2 := measurable_taggedKillingHeight
  have hB : MeasurableSet B := by
    exact measurableSet_lt (measurable_coe_real_ereal.comp hhit) hkill
  obtain ⟨A, hA, htrace⟩ :=
    exists_trace_of_measurableSet (X := (ℕ → Sign) × I) hB
  refine ⟨A, hA, ?_⟩
  intro f w t
  exact htrace f (w, t)

end LISPowerLaw.Proofs.CellMeasurability

end
