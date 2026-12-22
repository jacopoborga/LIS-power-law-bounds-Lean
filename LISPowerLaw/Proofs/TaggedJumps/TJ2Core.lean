module

public import LISPowerLaw.Proofs.TaggedJumps.MeasurableIndex
public import LISPowerLaw.Proofs.TaggedJumps.MeasurableClock
public import LISPowerLaw.Proofs.TaggedJumps.IndexedMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- The positive split indices of a continuous path and a tag. -/
def taggedSplitIndexSet (z : C(I, ℝ) × I) : Set ℕ :=
  {j | positiveSplitMinCandidate j z}

/-- The logarithmic size assigned to a rational minimum index. The value off the split-index set
extends the map to its full measurable carrier. -/
noncomputable def taggedSplitCandidateSize (j : ℕ) (z : C(I, ℝ) × I) : ℝ := by
  classical
  exact if positiveSplitMinCandidate j z then
    Real.log (taggedFragmentLengthLeft z.1 z.2
      (z.1 (CellMeasurability.ratMinSelector j z.1))) -
      Real.log (taggedFragmentLength z.1 z.2
        (z.1 (CellMeasurability.ratMinSelector j z.1)))
  else 1

/-- The time/size atom assigned to a rational minimum index. -/
noncomputable def taggedSplitCandidateAtom (j : ℕ) (z : C(I, ℝ) × I) :
    ℝ≥0 × Set.Ioi (0 : ℝ) := by
  classical
  refine (taggedMinCandidateClock j z, ?_)
  refine ⟨taggedSplitCandidateSize j z, ?_⟩
  by_cases hc : positiveSplitMinCandidate j z
  · change 0 < (if positiveSplitMinCandidate j z then
        Real.log (taggedFragmentLengthLeft z.1 z.2
          (z.1 (CellMeasurability.ratMinSelector j z.1))) -
          Real.log (taggedFragmentLength z.1 z.2
            (z.1 (CellMeasurability.ratMinSelector j z.1))) else 1)
    rw [ite_eq_left hc]
    dsimp [positiveSplitMinCandidate] at hc
    rcases hc with ⟨_, _, _, _, hlen, hdrop⟩
    exact sub_pos.mpr (Real.log_lt_log hlen hdrop)
  · change 0 < (if positiveSplitMinCandidate j z then
        Real.log (taggedFragmentLengthLeft z.1 z.2
          (z.1 (CellMeasurability.ratMinSelector j z.1))) -
          Real.log (taggedFragmentLength z.1 z.2
            (z.1 (CellMeasurability.ratMinSelector j z.1))) else 1)
    simp [hc]

/-- The candidate atom map is measurable. -/
theorem measurable_taggedSplitCandidateAtom (j : ℕ) :
    Measurable (taggedSplitCandidateAtom j) := by
  let m : C(I, ℝ) × I → I := fun z => CellMeasurability.ratMinSelector j z.1
  have hm : Measurable m := (CellMeasurability.measurable_ratMinSelector j).comp measurable_fst
  let args : C(I, ℝ) × I → C(I, ℝ) × I × ℝ := fun z => (z.1, z.2, z.1 (m z))
  have hargs : Measurable args := measurable_fst.prodMk (measurable_snd.prodMk
    (continuous_eval.measurable.comp (measurable_fst.prodMk hm)))
  have hlen : Measurable (fun z : C(I, ℝ) × I =>
      taggedFragmentLength z.1 z.2 (z.1 (m z))) :=
    CellMeasurability.measurable_taggedFragmentLength.comp hargs
  have hleft : Measurable (fun z : C(I, ℝ) × I =>
      taggedFragmentLengthLeft z.1 z.2 (z.1 (m z))) :=
    CellMeasurability.measurable_taggedFragmentLengthLeft.comp hargs
  have hsize : Measurable (taggedSplitCandidateSize j) := by
    unfold taggedSplitCandidateSize
    classical
    exact Measurable.ite (measurableSet_positiveSplitMinCandidate j)
      ((Real.measurable_log.comp hleft).sub (Real.measurable_log.comp hlen)) measurable_const
  exact (Measurable.prodMk (measurable_taggedMinCandidateClock j)
    (Measurable.subtype_mk hsize)).comp measurable_id

/-- Reindexing tagged marked jumps by measurable rational minimum indices, on continuous paths. -/
theorem taggedMarkedJumpMeasure_eq_sum_over_splitIndices
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e) :
    taggedMarkedJumpMeasure e s t =
      Measure.sum fun j : taggedSplitIndexSet (e, t) =>
        Measure.dirac ((taggedSplitCandidateAtom j.1 (e, t)).1,
          (taggedSplitCandidateAtom j.1 (e, t)).2, s j.1) := by
  let A := {x : ℝ × Sign // 0 < x.1 ∧
    x.1 ∈ branchingHeights e s x.2 ∧
    0 < taggedFragmentLength e t x.1 ∧
    taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}
  let J := taggedSplitIndexSet (e, t)
  let f : A → Set.range (taggedSourceMinSignIndex e s t) :=
    fun x => ⟨taggedSourceMinSignIndex e s t x, ⟨x, rfl⟩⟩
  have heq (j : Set.range (taggedSourceMinSignIndex e s t)) :
      positiveSplitMinCandidate j.1 (e, t) := by
    obtain ⟨x, hx⟩ := j.2
    exact (positiveSplitMinCandidate_iff_sourceIndex e s t j.1 hreg).2 ⟨x, hx⟩
  have hsurj : Function.Surjective (fun j : Set.range (taggedSourceMinSignIndex e s t) =>
      (⟨j.1, heq j⟩ : J)) := by
    intro j
    obtain ⟨x, hx⟩ :=
      (positiveSplitMinCandidate_iff_sourceIndex e s t j.1 hreg).1 j.2
    refine ⟨⟨taggedSourceMinSignIndex e s t x, ⟨x, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact hx
  have hbij : Function.Bijective (fun j : Set.range (taggedSourceMinSignIndex e s t) =>
      (⟨j.1, heq j⟩ : J)) := by
    constructor
    · intro j k hjk
      have hval : j.1 = k.1 := by
        simpa using congrArg (fun y : J => y.1) hjk
      exact Subtype.ext hval
    · exact hsurj
  let E : Set.range (taggedSourceMinSignIndex e s t) ≃ J := Equiv.ofBijective _ hbij
  rw [taggedMarkedJumpMeasure_eq_sum_over_selectedMinSignIndices]
  let R := taggedSourceMinSignIndexEquivRange e s t
  have hreindex :
      Measure.sum (fun r : Set.range (taggedSourceMinSignIndex e s t) =>
          Measure.dirac (taggedSourceMeasureAtom e s t (R.symm r))) =
        Measure.sum (fun j : J =>
          Measure.dirac (taggedSourceMeasureAtom e s t (R.symm (E.symm j)))) := by
    simpa only [Equiv.symm_apply_apply] using
      (measure_sum_reindex_equiv E
        (fun j : J => Measure.dirac (taggedSourceMeasureAtom e s t (R.symm (E.symm j)))))
  calc
    Measure.sum (fun r : Set.range (taggedSourceMinSignIndex e s t) =>
        Measure.dirac (taggedSourceMeasureAtom e s t (R.symm r))) =
      Measure.sum (fun j : J => Measure.dirac
        (taggedSourceMeasureAtom e s t (R.symm (E.symm j)))) := hreindex
    _ = Measure.sum (fun j : J => Measure.dirac
        ((taggedSplitCandidateAtom j.1 (e, t)).1,
          (taggedSplitCandidateAtom j.1 (e, t)).2, s j.1)) := by
      congr 1
      funext j
      have hR : taggedSourceMinSignIndex e s t (R.symm (E.symm j)) =
          (E.symm j).1 := congrArg Subtype.val (R.apply_symm_apply (E.symm j))
      have hE : (E.symm j).1 = j.1 := congrArg Subtype.val (E.apply_symm_apply j)
      have hindex : taggedSourceMinSignIndex e s t (R.symm (E.symm j)) = j.1 := hR.trans hE
      have hc : positiveSplitMinCandidate j.1 (e, t) := j.2
      have hcData := hc
      dsimp [positiveSplitMinCandidate] at hcData
      obtain ⟨hunique, hleast, hmI, hlevel, hlen, hdrop⟩ := hcData
      let source := R.symm (E.symm j)
      let m := Classical.choose (taggedSourceMinSignIndex_spec e s t source)
      have hsource := Classical.choose_spec (taggedSourceMinSignIndex_spec e s t source)
      obtain ⟨hmI', hsign, hvalue, hsignj, _, _⟩ := hsource
      have hselector := taggedSourceMinSignIndex_ratMinSelector_eq e s t
        source
      have hm : CellMeasurability.ratMinSelector j.1 e = m := by
        simpa [hindex, m, source] using hselector
      have hheight : e (CellMeasurability.ratMinSelector j.1 e) =
          source.1.1 := by
        rw [hm]
        exact hvalue
      have hclock :
          (taggedLampertiClock e t ⟨source.1.1, le_of_lt source.2.1⟩).toNNReal =
          taggedMinCandidateClock j.1 (e, t) := by
        have hsub : (⟨source.1.1, le_of_lt source.2.1⟩ : Set.Ici (0 : ℝ)) =
            ⟨e (CellMeasurability.ratMinSelector j.1 e), hlevel.le⟩ :=
          Subtype.ext hheight.symm
        rw [hsub]
        exact (taggedMinCandidateClock_eq_taggedLampertiClock e t j.1 hlevel).symm
      apply congrArg Measure.dirac
      apply Prod.ext
      · exact hclock
      · apply Prod.ext
        · apply Subtype.ext
          simp only [taggedSplitCandidateAtom, taggedSourceMeasureAtom]
          unfold taggedSplitCandidateSize
          rw [ite_eq_left hc]
          rw [← hheight]
        · calc
            source.1.2 = s (taggedSourceMinSignIndex e s t source) := hsignj.symm
            _ = s j.1 := congrArg s hindex

end LISPowerLaw.Proofs.TaggedJumps

end
