module

public import LISPowerLaw.Proofs.TaggedJumps.TJ2Core
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- Rational points of the unit interval. -/
abbrev RationalUnit := Set.Icc (0 : ℚ) 1

/-- The real unit-interval point represented by a rational unit point. -/
def rationalUnitPoint (q : RationalUnit) : I :=
  ⟨(q.1 : ℝ), by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩

/-- Rational points are dense in the unit interval. -/
theorem denseRange_rationalUnitPoint : DenseRange rationalUnitPoint := by
  change Dense (Set.range rationalUnitPoint)
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx0 : x = 0
  · refine ⟨rationalUnitPoint ⟨0, by norm_num⟩, ⟨?_, ?_⟩⟩
    · subst x
      simpa [rationalUnitPoint] using hε
    · exact ⟨⟨0, by norm_num⟩, rfl⟩
  by_cases hx1 : x = 1
  · refine ⟨rationalUnitPoint ⟨1, by norm_num⟩, ⟨?_, ?_⟩⟩
    · subst x
      simpa [rationalUnitPoint] using hε
    · exact ⟨⟨1, by norm_num⟩, rfl⟩
  have hx0' : (x : ℝ) ≠ 0 := by
    intro h
    exact hx0 (Subtype.ext h)
  have hx1' : (x : ℝ) ≠ 1 := by
    intro h
    exact hx1 (Subtype.ext h)
  have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0')
  have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1'
  let y := min (1 : ℝ) ((x : ℝ) + ε)
  have hxy : (x : ℝ) < y := lt_min hxlt (by linarith)
  obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hxy
  have hqpos : 0 < (q : ℚ) := by exact_mod_cast hxpos.trans hqx
  let qU : RationalUnit := ⟨q, ⟨hqpos.le,
    by exact_mod_cast (lt_of_lt_of_le hqy (min_le_left _ _)).le⟩⟩
  refine ⟨rationalUnitPoint qU, ⟨?_, ?_⟩⟩
  · change dist (q : ℝ) (x : ℝ) < ε
    have hdist : |(q : ℝ) - (x : ℝ)| < ε := by
      rw [abs_of_pos (sub_pos.mpr hqx)]
      have hqupper : (q : ℝ) < (x : ℝ) + ε := lt_of_lt_of_le hqy (min_le_right _ _)
      linarith
    simpa [Real.dist_eq] using hdist
  · exact ⟨qU, rfl⟩

/-- Evaluation of a continuous path on rational unit points. -/
def continuousPathCode (e : C(I, ℝ)) : RationalUnit → ℝ := fun q => e (rationalUnitPoint q)

/-- The rational evaluation code determines a continuous path uniquely. -/
theorem continuousPathCode_injective : Function.Injective continuousPathCode := by
  intro e f hef
  have hfun : (e : I → ℝ) = f := by
    apply denseRange_rationalUnitPoint.equalizer e.continuous f.continuous
    funext q
    exact congrFun hef q
  ext x
  exact congrFun hfun x

/-- Continuity of the rational evaluation code. -/
theorem continuous_continuousPathCode : Continuous continuousPathCode := by
  apply continuous_pi_iff.mpr
  intro q
  exact continuous_eval.comp (continuous_id.prodMk continuous_const)

/-- Continuous paths embed measurably into their rational evaluation codes. -/
theorem continuousPathCodeEmbedding :
    MeasurableEmbedding continuousPathCode :=
  continuous_continuousPathCode.measurableEmbedding continuousPathCode_injective
/-- Rational evaluation code of a raw path. -/
def rawPathCode (f : I → ℝ) : RationalUnit → ℝ := fun q => f (rationalUnitPoint q)

/-- The rational evaluation code is measurable on the raw function space. -/
theorem measurable_rawPathCode : Measurable rawPathCode := by
  apply measurable_pi_iff.mpr
  intro q
  exact measurable_pi_apply (rationalUnitPoint q)

/-- A measurable continuous representative reconstructed from the rational values of a raw path.
For a continuous raw path this representative is the original path. -/
noncomputable def rawPathContinuousRepresentative (f : I → ℝ) : C(I, ℝ) := by
  exact continuousPathCodeEmbedding.invFun (rawPathCode f)

/-- The representative reconstructs any continuous path exactly. -/
theorem rawPathContinuousRepresentative_coe (e : C(I, ℝ)) :
    rawPathContinuousRepresentative e = e := by
  change continuousPathCodeEmbedding.invFun (continuousPathCode e) = e
  exact continuousPathCodeEmbedding.leftInverse_invFun e

/-- The representative map from raw paths to continuous paths is measurable. -/
theorem measurable_rawPathContinuousRepresentative :
    Measurable rawPathContinuousRepresentative := by
  exact continuousPathCodeEmbedding.measurable_invFun.comp measurable_rawPathCode

/-- The tagged split-index set extended measurably to all raw paths. -/
noncomputable def rawTaggedSplitIndexSet (b : (I → ℝ) × I) : Set ℕ :=
  taggedSplitIndexSet (rawPathContinuousRepresentative b.1, b.2)

/-- The tagged time/size atom extended measurably to all raw paths. -/
noncomputable def rawTaggedSplitCandidateAtom (j : ℕ) (b : (I → ℝ) × I) :
    ℝ≥0 × Set.Ioi (0 : ℝ) :=
  taggedSplitCandidateAtom j (rawPathContinuousRepresentative b.1, b.2)

/-- Membership in the raw tagged split-index set is measurable. -/
theorem measurableSet_rawTaggedSplitIndexSet (j : ℕ) :
    MeasurableSet {b : (I → ℝ) × I | j ∈ rawTaggedSplitIndexSet b} := by
  have hmap : Measurable fun b : (I → ℝ) × I =>
      (rawPathContinuousRepresentative b.1, b.2) :=
    measurable_rawPathContinuousRepresentative.comp measurable_fst |>.prodMk measurable_snd
  exact measurableSet_positiveSplitMinCandidate j |>.preimage hmap

/-- The raw tagged time/size atom map is measurable. -/
theorem measurable_rawTaggedSplitCandidateAtom (j : ℕ) :
    Measurable (rawTaggedSplitCandidateAtom j) := by
  have hmap : Measurable fun b : (I → ℝ) × I =>
      (rawPathContinuousRepresentative b.1, b.2) :=
    measurable_rawPathContinuousRepresentative.comp measurable_fst |>.prodMk measurable_snd
  exact measurable_taggedSplitCandidateAtom j |>.comp hmap

end LISPowerLaw.Proofs.TaggedJumps

end
