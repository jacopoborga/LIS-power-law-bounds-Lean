module

public import LISPowerLaw.Proofs.TaggedJumps.JumpConverse
public import LISPowerLaw.Proofs.TaggedJumps.JumpGeometry
public import LISPowerLaw.Proofs.TaggedJumps.JumpAtom

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

open LISPowerLaw.Proofs.Lamperti

/-- Every positive jump of the tagged Lamperti path is represented by a tagged source atom. -/
theorem exists_taggedSourceAtom_for_pathJump
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u)
    (hF : IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤)
    (j : {u : ℝ≥0 // 0 < u ∧
      Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u <
        (taggedLampertiXi e t u).toReal}) :
    ∃ x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1},
      (taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal = j.1 ∧
        ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
          (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
            Real.log (taggedFragmentLength e t x.1.1),
            sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ))) =
          Subordinator.pathJumpAtom
            (fun v => (taggedLampertiXi e t v).toReal) j := by
  have huFinite : Lamperti.xiOf (fun r => taggedFragmentLength e t r) j.1 ≠ ⊤ := by
    simpa only [taggedLampertiXi_eq_xiOf] using hfin j.1
  have hjump : Function.leftLim
      (fun v => (Lamperti.xiOf (fun r => taggedFragmentLength e t r) v).toReal) j.1 <
        (Lamperti.xiOf (fun r => taggedFragmentLength e t r) j.1).toReal := by
    simpa only [taggedLampertiXi_eq_xiOf] using j.2.2
  obtain ⟨h, hh, hH, hclock, hdrop⟩ :=
    exists_strict_drop_of_lamperti_jump
      (fun r => taggedFragmentLength e t r) (e t) hF j.1 j.2.1 huFinite hjump
  have hlen : 0 < taggedFragmentLength e t h := hF.pos_of_lt hh.le hH
  obtain ⟨x, hxheight⟩ := exists_taggedSourceAtom_of_taggedFragment_drop
    e s t h hreg hpos hlen hdrop
  have hclockx' :
      taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩ =
        taggedLampertiClock e t ⟨h, hh.le⟩ := by
    congr 1
    exact Subtype.ext hxheight
  have hclockx :
      (taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal = j.1 := by
    rw [hclockx']
    simpa only [taggedLampertiClock_eq_clockOf] using hclock
  obtain ⟨j', hAtom⟩ := taggedSource_atom_is_pathJumpAtom e s t hF x
  have htime' :
      (taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal = j'.1 :=
    congrArg Prod.fst hAtom
  have hj' : j' = j := Subtype.ext (htime'.symm.trans hclockx)
  refine ⟨x, hclockx, ?_⟩
  simpa only [hj'] using hAtom

end LISPowerLaw.Proofs.TaggedJumps

end
