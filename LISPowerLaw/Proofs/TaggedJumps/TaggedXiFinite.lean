module
public import LISPowerLaw.Proofs.TaggedJumps.TaggedLampertiPath

public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.Lamperti.PathBasics
@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.Lamperti
open scoped unitInterval ENNReal NNReal

/-- A finite tagged Lamperti value is the real coercion of its real coordinate. -/
theorem taggedLampertiXi_eq_coe_toReal
    (e : C(I, ℝ)) (t : I) (u : ℝ≥0)
    (hpos : ∀ v : I, v ∈ Set.Ioo (0 : I) 1 → 0 < e v)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (hfin : taggedLampertiXi e t u ≠ ⊤) :
    ((taggedLampertiXi e t u).toReal : EReal) = taggedLampertiXi e t u := by
  have hF := taggedFragmentLength_isLampertiPath e t hpos ht
  have hxi : taggedLampertiXi e t = Lamperti.xiOf (fun r => taggedFragmentLength e t r) := rfl
  have hnonneg : 0 ≤ taggedLampertiXi e t u := by
    rw [hxi]
    exact Lamperti.xiOf_nonneg hF u
  have hbot : taggedLampertiXi e t u ≠ ⊥ := by
    intro h
    have hlt : (⊥ : EReal) < taggedLampertiXi e t u :=
      (EReal.bot_lt_coe 0).trans_le hnonneg
    rw [h] at hlt
    exact (lt_irrefl ⊥) hlt
  exact EReal.coe_toReal hfin hbot

end LISPowerLaw.Proofs.TaggedJumps

end
