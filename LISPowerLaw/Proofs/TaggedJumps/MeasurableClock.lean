module

public import LISPowerLaw.Frozen.D87_taggedLampertiClock
public import LISPowerLaw.Proofs.CellMeasurability.LeftLength
public import LISPowerLaw.Proofs.CellMeasurability.BalancedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

private noncomputable def taggedClockKernel
    (p : C(I, ℝ) × I × Set.Ici (0 : ℝ)) (r : ℝ) : ℝ≥0∞ :=
  if r ∈ Set.Ioc (0 : ℝ) (p.2.2 : ℝ) then
    if taggedFragmentLength p.1 p.2.1 r = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength p.1 p.2.1 r))
  else 0

/-- The tagged Lamperti clock is measurable in the continuous path, tag, and height. -/
theorem measurable_taggedLampertiClock :
    Measurable fun z : C(I, ℝ) × I × Set.Ici (0 : ℝ) =>
      taggedLampertiClock z.1 z.2.1 z.2.2 := by
  have hlen : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      taggedFragmentLength z.1.1 z.1.2.1 z.2 := by
    let hcoords : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
        (z.1.1, (z.1.2.1, z.2)) := by
      exact (measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact CellMeasurability.measurable_taggedFragmentLength.comp hcoords
  have hreal : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      1 / Real.sqrt (taggedFragmentLength z.1.1 z.1.2.1 z.2) := by
    exact measurable_const.div (Real.continuous_sqrt.measurable.comp hlen)
  have hbase : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      if taggedFragmentLength z.1.1 z.1.2.1 z.2 = 0 then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength z.1.1 z.1.2.1 z.2)) := by
    have hzero : MeasurableSet {z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ |
        taggedFragmentLength z.1.1 z.1.2.1 z.2 = 0} :=
      measurableSet_eq_fun hlen measurable_const
    exact Measurable.ite hzero measurable_const (ENNReal.measurable_ofReal.comp hreal)
  have hlow : MeasurableSet {z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ |
      (0 : ℝ) < z.2} := measurableSet_lt measurable_const measurable_snd
  have hhigh : MeasurableSet {z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ |
      z.2 ≤ (z.1.2.2 : ℝ)} :=
    measurableSet_le measurable_snd
      (continuous_subtypeVal.measurable.comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hset : MeasurableSet {z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ |
      z.2 ∈ Set.Ioc (0 : ℝ) (z.1.2.2 : ℝ)} := by
    change MeasurableSet
      ({z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ | 0 < z.2} ∩
        {z | z.2 ≤ (z.1.2.2 : ℝ)})
    exact hlow.inter hhigh
  have hkernel : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      taggedClockKernel z.1 z.2 := by
    change Measurable (fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      if z.2 ∈ Set.Ioc (0 : ℝ) (z.1.2.2 : ℝ) then
        if taggedFragmentLength z.1.1 z.1.2.1 z.2 = 0 then ⊤ else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength z.1.1 z.1.2.1 z.2))
        else 0)
    exact Measurable.ite hset hbase measurable_const
  have hintegral : Measurable fun p : C(I, ℝ) × I × Set.Ici (0 : ℝ) =>
      ∫⁻ r, taggedClockKernel p r ∂(volume : Measure ℝ) :=
    hkernel.lintegral_prod_right'
  have hEq (p : C(I, ℝ) × I × Set.Ici (0 : ℝ)) :
      (∫⁻ r, taggedClockKernel p r ∂(volume : Measure ℝ)) =
        taggedLampertiClock p.1 p.2.1 p.2.2 := by
    rw [taggedLampertiClock]
    rw [← lintegral_indicator (measurableSet_Ioc)]
    have heq : taggedClockKernel p = (Set.Ioc (0 : ℝ) (p.2.2 : ℝ)).indicator
        (fun r => if taggedFragmentLength p.1 p.2.1 r = 0 then ⊤ else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength p.1 p.2.1 r))) := by
      funext r
      by_cases hr : r ∈ Set.Ioc (0 : ℝ) (p.2.2 : ℝ) <;>
        simp [taggedClockKernel, hr, Set.indicator]
    rw [heq]
  have hfun : (fun p : C(I, ℝ) × I × Set.Ici (0 : ℝ) =>
      ∫⁻ r, taggedClockKernel p r ∂(volume : Measure ℝ)) =
      fun p => taggedLampertiClock p.1 p.2.1 p.2.2 := funext hEq
  rw [← hfun]
  exact hintegral

/-- A total nonnegative clock coordinate for the rational minimum at index `j`. -/
noncomputable def taggedMinCandidateClock (j : ℕ) (z : C(I, ℝ) × I) : ℝ≥0 :=
  (taggedLampertiClock z.1 z.2
    ⟨max 0 (z.1 (CellMeasurability.ratMinSelector j z.1)), le_max_left _ _⟩).toNNReal

/-- The clock coordinate of a fixed rational minimum is measurable. -/
theorem measurable_taggedMinCandidateClock (j : ℕ) :
    Measurable (taggedMinCandidateClock j) := by
  have heval : Measurable fun z : C(I, ℝ) × I =>
      z.1 (CellMeasurability.ratMinSelector j z.1) := by
    exact continuous_eval.measurable.comp
      (measurable_fst.prodMk
        ((CellMeasurability.measurable_ratMinSelector j).comp measurable_fst))
  have hheight : Measurable fun z : C(I, ℝ) × I =>
      (⟨max 0 (z.1 (CellMeasurability.ratMinSelector j z.1)),
        le_max_left _ _⟩ : Set.Ici (0 : ℝ)) := by
    exact Measurable.subtype_mk (measurable_const.max heval)
  have hclock : Measurable fun z : C(I, ℝ) × I =>
      taggedLampertiClock z.1 z.2
        ⟨max 0 (z.1 (CellMeasurability.ratMinSelector j z.1)), le_max_left _ _⟩ := by
    exact measurable_taggedLampertiClock.comp
      (measurable_fst.prodMk (measurable_snd.prodMk hheight))
  exact hclock.ennreal_toNNReal

/-- On positive split-minimum candidates, the total coordinate is the exact tagged clock value. -/
theorem taggedMinCandidateClock_eq_taggedLampertiClock
    (e : C(I, ℝ)) (t : I) (j : ℕ)
    (hpos : 0 < e (CellMeasurability.ratMinSelector j e)) :
    taggedMinCandidateClock j (e, t) =
      (taggedLampertiClock e t
        ⟨e (CellMeasurability.ratMinSelector j e), hpos.le⟩).toNNReal := by
  unfold taggedMinCandidateClock
  apply congrArg ENNReal.toNNReal
  change taggedLampertiClock e t
      (⟨max 0 (e (CellMeasurability.ratMinSelector j e)), le_max_left _ _⟩ :
        Set.Ici (0 : ℝ)) = _
  exact congrArg (taggedLampertiClock e t)
    (Subtype.ext (max_eq_right hpos.le))

end LISPowerLaw.Proofs.TaggedJumps

end
