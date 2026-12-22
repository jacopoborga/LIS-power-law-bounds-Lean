module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TaggedLaw.TL5Length

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private noncomputable def clockKernel (p : C(I, ℝ) × I × Set.Ici (0 : ℝ))
    (r : ℝ) : ℝ≥0∞ :=
  if r ∈ Set.Ioc (0 : ℝ) (p.2.2 : ℝ) then
    if taggedFragmentLength p.1 p.2.1 r = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength p.1 p.2.1 r))
  else 0

/-- The inverse tagged clock is measurable in the continuous path, tag, and height. -/
theorem measurable_taggedLampertiClock_tlaw :
    Measurable fun z : C(I, ℝ) × I × Set.Ici (0 : ℝ) =>
      taggedLampertiClock z.1 z.2.1 z.2.2 := by
  have hlen : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      taggedFragmentLength z.1.1 z.1.2.1 z.2 := by
    let hcoords : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
        (z.1.1, (z.1.2.1, z.2)) := by
      exact (measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact measurable_taggedFragmentLength_tlaw.comp hcoords
  have hreal : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      1 / Real.sqrt (taggedFragmentLength z.1.1 z.1.2.1 z.2) := by
    exact measurable_const.div (Real.continuous_sqrt.measurable.comp
      hlen)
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
    change MeasurableSet ({z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ |
      0 < z.2} ∩ {z | z.2 ≤ (z.1.2.2 : ℝ)})
    exact hlow.inter hhigh
  have hkernel : Measurable fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      clockKernel z.1 z.2 := by
    change Measurable (fun z : (C(I, ℝ) × I × Set.Ici (0 : ℝ)) × ℝ =>
      if z.2 ∈ Set.Ioc (0 : ℝ) (z.1.2.2 : ℝ) then
        if taggedFragmentLength z.1.1 z.1.2.1 z.2 = 0 then ⊤ else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength z.1.1 z.1.2.1 z.2))
      else 0)
    exact Measurable.ite hset hbase measurable_const
  have hintegral : Measurable fun p : C(I, ℝ) × I × Set.Ici (0 : ℝ) =>
      ∫⁻ r, clockKernel p r ∂(volume : Measure ℝ) :=
    hkernel.lintegral_prod_right'
  have hEq (p : C(I, ℝ) × I × Set.Ici (0 : ℝ)) :
      (∫⁻ r, clockKernel p r ∂(volume : Measure ℝ)) =
        taggedLampertiClock p.1 p.2.1 p.2.2 := by
    rw [taggedLampertiClock]
    rw [← lintegral_indicator (measurableSet_Ioc)]
    have heq : clockKernel p = (Set.Ioc (0 : ℝ) (p.2.2 : ℝ)).indicator
        (fun r => if taggedFragmentLength p.1 p.2.1 r = 0 then ⊤ else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength p.1 p.2.1 r))) := by
      funext r
      by_cases hr : r ∈ Set.Ioc (0 : ℝ) (p.2.2 : ℝ) <;>
        simp [clockKernel, hr, Set.indicator]
    rw [heq]
  have hfun : (fun p : C(I, ℝ) × I × Set.Ici (0 : ℝ) =>
      ∫⁻ r, clockKernel p r ∂(volume : Measure ℝ)) =
      fun p => taggedLampertiClock p.1 p.2.1 p.2.2 := funext hEq
  rw [← hfun]
  exact hintegral

end LISPowerLaw.Proofs.TaggedLaw

end
