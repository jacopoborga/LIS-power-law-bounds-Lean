module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelRawEval

/-! A measurable split-child map on raw stopped-path coordinates. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Join two raw stopped paths at their duration seam, add the barrier, and normalize by the
square root of the total duration. The supplied NNReal values are their forward durations. -/
noncomputable def rawStoppedSplitPair (y : ℝ)
    (z : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0)) : (I → ℝ) × I :=
  let a : ℝ := (z.2.1 : ℝ)
  let b : ℝ := (z.2.2 : ℝ)
  let L : ℝ := a + b
  ((fun u : I =>
      if (u : ℝ) < b / L then
        (measurableRawEval (z.1.2, Real.toNNReal (max 0 (b - (u : ℝ) * L))) + y) /
          Real.sqrt L
      else
        (measurableRawEval (z.1.1, Real.toNNReal (max 0 ((u : ℝ) * L - b))) + y) /
          Real.sqrt L),
    Set.projIcc 0 1 zero_le_one (b / L))

/-- The ordinary evaluation formula represented by `rawStoppedSplitPair` when both input paths
are continuous. -/
noncomputable def rawStoppedSplitPairEval (y : ℝ)
    (z : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0)) : (I → ℝ) × I :=
  let a : ℝ := (z.2.1 : ℝ)
  let b : ℝ := (z.2.2 : ℝ)
  let L : ℝ := a + b
  ((fun u : I =>
      if (u : ℝ) < b / L then
        (z.1.2 (Real.toNNReal (max 0 (b - (u : ℝ) * L))) + y) / Real.sqrt L
      else
        (z.1.1 (Real.toNNReal (max 0 ((u : ℝ) * L - b))) + y) / Real.sqrt L),
    Set.projIcc 0 1 zero_le_one (b / L))

/-- The measurable raw-coordinate split agrees with ordinary variable-time evaluation on
continuous stopped paths. -/
theorem rawStoppedSplitPair_eq_eval (y : ℝ)
    (z : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0))
    (hback : Continuous z.1.2) (hfwd : Continuous z.1.1) :
    rawStoppedSplitPair y z = rawStoppedSplitPairEval y z := by
  apply Prod.ext
  · funext u
    by_cases hu : (u : ℝ) < (z.2.2 : ℝ) /
        ((z.2.1 : ℝ) + (z.2.2 : ℝ))
    · simp [rawStoppedSplitPair, rawStoppedSplitPairEval, hu,
        measurableRawEval_eq_of_continuous hback]
    · simp [rawStoppedSplitPair, rawStoppedSplitPairEval, hu,
        measurableRawEval_eq_of_continuous hfwd]
  · rfl

/-- The split-child map is measurable even though its raw input paths are product-measurable
functions and its evaluation times depend on the supplied durations. -/
theorem measurable_rawStoppedSplitPair (y : ℝ) :
    Measurable (rawStoppedSplitPair y) := by
  let a : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0) → ℝ :=
    fun z => (z.2.1 : ℝ)
  let b : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0) → ℝ :=
    fun z => (z.2.2 : ℝ)
  let L : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0) → ℝ := fun z => a z + b z
  have ha : Measurable a := by
    dsimp [a]
    exact NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)
  have hb : Measurable b := by
    dsimp [b]
    exact NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_snd)
  have hL : Measurable L := by
    dsimp [L]
    exact ha.add hb
  have htimeBack : ∀ u : I, Measurable (fun z =>
      Real.toNNReal (max 0 (b z - (u : ℝ) * L z))) := by
    intro u
    have hu : Measurable (fun _ :
        ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0) => (u : ℝ)) := measurable_const
    exact measurable_real_toNNReal.comp
      (measurable_const.max (hb.sub (hu.mul hL)))
  have htimeForward : ∀ u : I, Measurable (fun z =>
      Real.toNNReal (max 0 ((u : ℝ) * L z - b z))) := by
    intro u
    have hu : Measurable (fun _ :
        ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℝ≥0 × ℝ≥0) => (u : ℝ)) := measurable_const
    exact measurable_real_toNNReal.comp
      (measurable_const.max ((hu.mul hL).sub hb))
  have hpath : Measurable (fun z => (rawStoppedSplitPair y z).1) := by
    apply measurable_pi_iff.mpr
    intro u
    dsimp [rawStoppedSplitPair]
    have hback : Measurable (fun z => measurableRawEval
        (z.1.2, Real.toNNReal (max 0 (b z - (u : ℝ) * L z)))) := by
      exact measurable_measurableRawEval.comp
        ((measurable_snd.comp measurable_fst).prodMk (htimeBack u))
    have hfwd : Measurable (fun z => measurableRawEval
        (z.1.1, Real.toNNReal (max 0 ((u : ℝ) * L z - b z)))) := by
      exact measurable_measurableRawEval.comp
        ((measurable_fst.comp measurable_fst).prodMk (htimeForward u))
    have hratio : Measurable (fun z => b z / L z) := hb.div hL
    have hbranch : MeasurableSet {z | (u : ℝ) < b z / L z} :=
      measurableSet_lt (measurable_const : Measurable fun _ => (u : ℝ)) hratio
    have hsqrt : Measurable (fun z => Real.sqrt (L z)) :=
      Real.continuous_sqrt.measurable.comp hL
    exact Measurable.ite hbranch
      ((hback.add measurable_const).div hsqrt)
      ((hfwd.add measurable_const).div hsqrt)
  have htag : Measurable (fun z => (rawStoppedSplitPair y z).2) := by
    dsimp [rawStoppedSplitPair]
    exact continuous_projIcc.measurable.comp (hb.div hL)
  exact hpath.prodMk htag

end LISPowerLaw.Proofs.TagBranching

end
