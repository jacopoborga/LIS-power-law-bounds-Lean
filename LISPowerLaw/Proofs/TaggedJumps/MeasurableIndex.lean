module

public import LISPowerLaw.Proofs.TaggedJumps.SourceIndex
public import LISPowerLaw.Proofs.CellMeasurability.LeftLength

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

def positiveSplitMinCandidate (j : ℕ)
    (z : C(I, ℝ) × I) : Prop :=
  let m := LISPowerLaw.Proofs.CellMeasurability.ratMinSelector j z.1
  IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 m ∧
    (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 m) ∧
    m ∈ Set.Ioo (0 : I) 1 ∧
    0 < z.1 m ∧
    0 < taggedFragmentLength z.1 z.2 (z.1 m) ∧
    taggedFragmentLength z.1 z.2 (z.1 m) < taggedFragmentLengthLeft z.1 z.2 (z.1 m)

/-- The event that a fixed least rational-interval index is a positive split minimum is measurable
in the continuous path and tag. -/
theorem measurableSet_positiveSplitMinCandidate (j : ℕ) :
    MeasurableSet {z : C(I, ℝ) × I | positiveSplitMinCandidate j z} := by
  let m : C(I, ℝ) × I → I := fun z =>
    LISPowerLaw.Proofs.CellMeasurability.ratMinSelector j z.1
  have hm : Measurable m :=
    (LISPowerLaw.Proofs.CellMeasurability.measurable_ratMinSelector j).comp measurable_fst
  have hpathArg : Measurable fun z : C(I, ℝ) × I => (z.1, m z) :=
    measurable_fst.prodMk hm
  have hunique : MeasurableSet {z : C(I, ℝ) × I |
      IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z)} :=
    LISPowerLaw.Proofs.CellMeasurability.measurableSet_uniqueMinOn_joint _ _ |>.preimage hpathArg
  have hleast : MeasurableSet {z : C(I, ℝ) × I |
      ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} := by
    have hterm (i : ℕ) : MeasurableSet {z : C(I, ℝ) × I |
        ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} := by
      have hu := LISPowerLaw.Proofs.CellMeasurability.measurableSet_uniqueMinOn_joint
        (ratInterval i).1 (ratInterval i).2
      exact hu.preimage hpathArg |>.compl
    rw [show {z : C(I, ℝ) × I |
        ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} =
      ⋂ i : ℕ, if i < j then
        {z : C(I, ℝ) × I | ¬ IsUniqueMinOn z.1
          (ratInterval i).1 (ratInterval i).2 (m z)} else Set.univ by
            ext z
            simp [Set.mem_iInter]]
    exact MeasurableSet.iInter fun i => by
      split_ifs
      · exact hterm i
      · exact MeasurableSet.univ
  have hmInterior : MeasurableSet {z : C(I, ℝ) × I | m z ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_Ioo.preimage hm
  have hEval : Measurable fun z : C(I, ℝ) × I => z.1 (m z) :=
    continuous_eval.measurable.comp hpathArg
  have hLevel : MeasurableSet {z : C(I, ℝ) × I | 0 < z.1 (m z)} :=
    measurableSet_lt measurable_const hEval
  let args : C(I, ℝ) × I → C(I, ℝ) × I × ℝ :=
    fun z => (z.1, z.2, z.1 (m z))
  have hargs : Measurable args := measurable_fst.prodMk (measurable_snd.prodMk hEval)
  have hLength : Measurable (fun z : C(I, ℝ) × I =>
      taggedFragmentLength z.1 z.2 (z.1 (m z))) :=
    LISPowerLaw.Proofs.CellMeasurability.measurable_taggedFragmentLength.comp hargs
  have hLengthLeft : Measurable (fun z : C(I, ℝ) × I =>
      taggedFragmentLengthLeft z.1 z.2 (z.1 (m z))) :=
    LISPowerLaw.Proofs.CellMeasurability.measurable_taggedFragmentLengthLeft.comp hargs
  have hLengthPos : MeasurableSet {z : C(I, ℝ) × I |
      0 < taggedFragmentLength z.1 z.2 (z.1 (m z))} :=
    measurableSet_lt measurable_const hLength
  have hDrop : MeasurableSet {z : C(I, ℝ) × I |
      taggedFragmentLength z.1 z.2 (z.1 (m z)) <
        taggedFragmentLengthLeft z.1 z.2 (z.1 (m z))} :=
    measurableSet_lt hLength hLengthLeft
  change MeasurableSet {z : C(I, ℝ) × I |
    IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z) ∧
      (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)) ∧
      m z ∈ Set.Ioo (0 : I) 1 ∧ 0 < z.1 (m z) ∧
      0 < taggedFragmentLength z.1 z.2 (z.1 (m z)) ∧
      taggedFragmentLength z.1 z.2 (z.1 (m z)) <
        taggedFragmentLengthLeft z.1 z.2 (z.1 (m z))}
  exact hunique.inter (hleast.inter
    (hmInterior.inter (hLevel.inter (hLengthPos.inter hDrop))))

/-- Under regularity, the measurable candidate indices are exactly the indices of the tagged
source atoms. -/
theorem positiveSplitMinCandidate_iff_sourceIndex
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (j : ℕ)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e) :
    positiveSplitMinCandidate j (e, t) ↔
      ∃ x : {x : ℝ × Sign // 0 < x.1 ∧
        x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1},
        taggedSourceMinSignIndex e s t x = j := by
  constructor
  · intro hc
    dsimp [positiveSplitMinCandidate] at hc
    obtain ⟨hunique, hleast, hmI, hlevel, hlength, hdrop⟩ := hc
    let m := LISPowerLaw.Proofs.CellMeasurability.ratMinSelector j e
    let x : {x : ℝ × Sign // 0 < x.1 ∧
        x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} :=
      ⟨(e m, s j), ⟨hlevel, ⟨m, hmI, ⟨j, hunique, hleast, rfl⟩, rfl⟩,
        hlength, hdrop⟩⟩
    refine ⟨x, ?_⟩
    obtain ⟨mx, hmxI, hmxSign, hmxValue, _, hmxUnique, hmxLeast⟩ :=
      taggedSourceMinSignIndex_spec e s t x
    have hmxLocal : IsLocalMin (fun u : I => e u) mx := minSign_isLocalMin hmxSign
    have hmLocal : IsLocalMin (fun u : I => e u) m := uniqueMinOn_isLocalMin hunique
    have hmxEq : mx = m :=
      interiorLocalMin_eq_of_value_eq e hreg hmxI hmI hmxLocal hmLocal
        (by simpa [x, m] using hmxValue)
    have hunique' : IsUniqueMinOn e (ratInterval j).1 (ratInterval j).2 mx := by
      simpa [hmxEq] using hunique
    have hleast' : ∀ i < j,
        ¬ IsUniqueMinOn e (ratInterval i).1 (ratInterval i).2 mx := by
      simpa [hmxEq] using hleast
    have hidx : taggedSourceMinSignIndex e s t x = j := by
      exact minSign_index_unique hmxUnique hmxLeast hunique' hleast'
    exact hidx
  · rintro ⟨x, hidx⟩
    let m := Classical.choose (taggedSourceMinSignIndex_spec e s t x)
    have hmdata := Classical.choose_spec (taggedSourceMinSignIndex_spec e s t x)
    obtain ⟨hmI, _, hvalue, _, hunique, hleast⟩ := hmdata
    have hselector := taggedSourceMinSignIndex_ratMinSelector_eq e s t x
    have hmSelector :
        LISPowerLaw.Proofs.CellMeasurability.ratMinSelector j e = m := by
      simpa [hidx, m] using hselector
    have hvalue' : e m = x.1.1 := by simpa [m] using hvalue
    dsimp [positiveSplitMinCandidate]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hidx, hmSelector, m] using hunique
    · simpa [hidx, hmSelector, m] using hleast
    · simpa [hmSelector, m] using hmI
    · rw [hmSelector, hvalue]
      exact x.2.1
    · rw [hmSelector]
      rw [hvalue']
      exact x.2.2.2.1
    · rw [hmSelector]
      rw [hvalue']
      exact x.2.2.2.2
end LISPowerLaw.Proofs.TaggedJumps

end
