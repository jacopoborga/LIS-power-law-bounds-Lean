module

public import LISPowerLaw.Proofs.TagBranching.UnitSplit
public import LISPowerLaw.Proofs.TagBranching.HeightSubstitution
public import LISPowerLaw.Proofs.TagBranching.CellMeasurable
public import LISPowerLaw.Proofs.TagBranching.VervaatOutsideReconstruction
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelTest
public import LISPowerLaw.Proofs.BridgeDecomp.RandomShift

/-! Test the height, outside data and child jointly. Decode continuous paths measurably,
reflect the height at the tag, then apply the two-sided bridge law with rescaled outer paths. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


theorem exists_pathDecoder :
    ∃ D : (I → ℝ) → C(I, ℝ), Measurable D ∧ ∀ f : C(I, ℝ), D f = f := by
  let c : C(I, ℝ) → I → ℝ := fun f => f
  have hm : Measurable[MeasurableSpace.comap c inferInstance] (id : C(I, ℝ) → C(I, ℝ)) := by
    have heq : MeasurableSpace.comap c inferInstance = (inferInstance : MeasurableSpace C(I, ℝ)) := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp [MeasurableSpace.pi, c, MeasurableSpace.comap_iSup, Function.comp_def]
    rw [heq]
    exact measurable_id
  obtain ⟨D, hD, he⟩ := hm.exists_eq_measurable_comp
  exact ⟨D, hD, fun f => (congrFun he f).symm⟩

def decodePath := exists_pathDecoder.choose

theorem measurable_decodePath : Measurable decodePath := exists_pathDecoder.choose_spec.1

@[simp] theorem decodePath_coe (f : C(I, ℝ)) : decodePath f = f :=
  exists_pathDecoder.choose_spec.2 f

theorem decodePath_mk (f : I → ℝ) (hf : Continuous f) :
    decodePath f = (⟨f, hf⟩ : C(I, ℝ)) := decodePath_coe ⟨f, hf⟩

def rawV (f : C(I, ℝ)) : ChildSpace :=
  (vervaat f, unitInterval.symm (firstArgmin f))

theorem measurable_rawV : Measurable rawV :=
  measurable_vervaat_raw.prodMk
    (unitInterval.measurable_symm.comp LISPowerLaw.Brownian.measurable_firstArgmin)

def tagValue (z : ChildSpace) : ℝ := decodePath z.1 z.2

theorem measurable_tagValue : Measurable tagValue :=
  continuous_eval.measurable.comp ((measurable_decodePath.comp measurable_fst).prodMk measurable_snd)

def testAt (φ : ChildSpace → ℝ≥0∞) (ψ : ℝ × OutsideSpace → ℝ≥0∞)
    (z : ChildSpace) (h : ℝ) : ℝ≥0∞ :=
  φ (rationalChildProxy (decodePath z.1, z.2, h)) *
    ψ (h, rationalOutsideProxy (decodePath z.1, z.2, h))

theorem measurable_testAt {φ : ChildSpace → ℝ≥0∞} {ψ : ℝ × OutsideSpace → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    Measurable (Function.uncurry (testAt φ ψ)) := by
  have hm : Measurable (fun z : ChildSpace × ℝ => (decodePath z.1.1, z.1.2, z.2)) :=
    (measurable_decodePath.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd)
  exact (hφ.comp (measurable_rationalChildProxy.comp hm)).mul
    (hψ.comp (measurable_snd.prodMk (measurable_rationalOutsideProxy.comp hm)))

def midTest (ψ : ℝ × OutsideSpace → ℝ≥0∞) (r : ℝ) (M : C(I, ℝ)) : ℝ≥0∞ :=
  ψ (-√(1-r) * M (firstArgmin M), centeredMiddleOutsideData (1-r) M)

theorem measurable_midTest {ψ : ℝ × OutsideSpace → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (Function.uncurry (midTest ψ)) := by
  have hd : Measurable (fun z : ℝ × C(I, ℝ) => 1 - z.1) := by fun_prop
  exact hψ.comp ((((Real.continuous_sqrt.measurable.comp hd).neg).mul
    (continuous_eval.measurable.comp (measurable_snd.prodMk
      (LISPowerLaw.Brownian.measurable_firstArgmin.comp measurable_snd)))).prodMk
    (measurable_centeredMiddleOutsideData.comp (hd.prodMk measurable_snd)))

def outerTest (φ : ChildSpace → ℝ≥0∞) (ψ : ℝ × OutsideSpace → ℝ≥0∞)
    (y : ℝ) (z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ)) : ℝ≥0∞ :=
  let X := (z.1, z.2.1)
  let r := splitLength y X
  if 0 < r then φ (rationalRawSplit y X) * midTest ψ r (decodePath z.2.2) else 0

theorem measurable_outerTest {φ : ChildSpace → ℝ≥0∞} {ψ : ℝ × OutsideSpace → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) (y : ℝ) :
    Measurable (outerTest φ ψ y) := by
  have hp : Measurable (fun z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) => (z.1, z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hr := (measurable_splitLength y).comp hp
  exact Measurable.ite (measurableSet_lt measurable_const hr)
    ((hφ.comp ((measurable_rationalRawSplit y).comp hp)).mul
      ((measurable_midTest hψ).comp (hr.prodMk
        (measurable_decodePath.comp measurable_snd.snd)))) measurable_const

theorem reflected_test_eq (φ : ChildSpace → ℝ≥0∞) (ψ : ℝ × OutsideSpace → ℝ≥0∞)
    {f : C(I, ℝ)} (hz : f 0 = 0) (he : f 0 = f 1)
    (hu : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f)
    {y : ℝ} (hy : 0 < y) (hg : fwdHit f y < bwdHit f y) :
    testAt φ ψ (rawV f) (tagValue (rawV f) - y) =
      outerTest φ ψ y (fwdPiece f y, bwdPiece f y, midPiece f y) := by
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f he⟩
  let t := unitInterval.symm (firstArgmin f)
  let h := tagValue (rawV f) - y
  have hd : decodePath (rawV f).1 = V := decodePath_coe V
  have hv : tagValue (rawV f) = -f (firstArgmin f) := by
    rw [tagValue, hd]
    change vervaat f t = _
    rw [vervaat_reflectedArgmin_eq_endpoint_drop he, ← he, hz, zero_sub]
  have hl : h + f (firstArgmin f) = -y := by unfold h; rw [hv]; ring
  have hm := bridgeLevel_hits_strict_min_of_unique_minimum hg hu
  have hh : 0 < h := by linarith
  obtain ⟨hs, ht⟩ := bridgeLevel_hits_strictly_bracket_argmin_of_liveVervaat hz he hh hy hl
  have ha : -y < f 0 := by rw [hz]; linarith
  have hb : -y < f 1 := by rwa [← he]
  have hs0 : 0 < (fwdHit f y : ℝ) := fwdHit_pos_of_start_above ha
  have ht1 : (bwdHit f y : ℝ) < 1 := bwdHit_lt_one_of_end_above hb
  have hit : {u : I | f u ≤ -y}.Nonempty := ⟨_, hm.le⟩
  have hi : t ∈ Set.Ioo (0 : I) 1 := by
    have h1 : (firstArgmin f : ℝ) < 1 := lt_trans ht ht1
    have h0 : 0 < (firstArgmin f : ℝ) := lt_trans hs0 hs
    change 0 < 1 - (firstArgmin f : ℝ) ∧ 1 - (firstArgmin f : ℝ) < 1
    constructor <;> linarith
  have hvh : h < V t := (vervaat_reflectedArgmin_alive_iff_positiveBridgeLevel hz he hl).2 hy
  have hlen : splitLength y (fwdPiece f y, bwdPiece f y) =
      (fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ)) := by
    simp only [splitLength, rationalHitBelowNN_fwdPiece_eq_fwdHit hit ha,
      rationalHitBelowNN_bwdPiece_eq_duration hit hb,
      Real.coe_toNNReal _ (fwdHit f y).property.1, Real.coe_toNNReal _ (sub_nonneg.mpr ht1.le)]
  have hpos : 0 < (fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ)) := by linarith
  change testAt φ ψ (rawV f) h = _
  unfold testAt
  rw [hd]
  change φ (rationalChildProxy (V,t,h)) * ψ (h, rationalOutsideProxy (V,t,h)) = _
  rw [rationalChildProxy_eq_childCoordinates_of_active V t h hi hvh,
    rationalOutsideProxy_eq_outside_of_active V t h hi hvh,
    vervaatCell_childPair_eq_bridgeLevelSplitPair he hl hm ha hb hs0 hs ht ht1,
    vervaatOutside_eq_centeredMiddleOutsideData he hl hm ha hb hs0 hs ht ht1 hg hu]
  dsimp only [outerTest]
  rw [hlen, ite_eq_left hpos, rationalRawSplit_bridgePieces_eq_bridgeLevelSplitPair hg ha hb,
    decodePath_mk _ (continuous_midPiece_of_fwdHit_lt_bwdHit hg), midTest,
    show 1 - ((fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ))) =
      (bwdHit f y : ℝ) - (fwdHit f y : ℝ) by ring,
    vervaat_level_eq_neg_sqrt_gap_mul_midPiece_minimum hg hu hs ht hl]
  rfl

def durationKernel (ψ : ℝ × OutsideSpace → ℝ≥0∞) (r : ℝ) (M : C(I, ℝ)) : ℝ≥0∞ :=
  if 0 < r then
    (if r < 1 then ENNReal.ofReal ((1-r) ^ (-(1 / 2 : ℝ))) else 0) * midTest ψ r M
  else 0

theorem measurable_durationKernel {ψ : ℝ × OutsideSpace → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (Function.uncurry (durationKernel ψ)) := by
  have hw : Measurable (fun z : ℝ × C(I, ℝ) =>
      if z.1 < 1 then ENNReal.ofReal ((1-z.1) ^ (-(1 / 2 : ℝ))) else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (by fun_prop) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (hw.mul (measurable_midTest hψ)) measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hi : iIndepFun (fun i ω t => W i t ω) P)
    {φ : ChildSpace → ℝ≥0∞} {ψ : ℝ × OutsideSpace → ℝ≥0∞}

include hB in
theorem reflected_event {y : ℝ} (hy : 0 < y) :
    {ω | y < tagValue (rawV (bridgePath (W 0) (hc 0) ω))} =ᵐ[P] bridgeLevelEvent W hc y := by
  filter_upwards [(hB 0).eval_zero_ae_eq_zero,
    ae_bridgePath_firstArgmin_unique_interior (hB 0) (hc 0)] with ω h0 hu
  let f := bridgePath (W 0) (hc 0) ω
  have hz : f 0 = 0 := by simp [f, bridgePath, h0]
  have he : f 0 = f 1 := by simp [f, bridgePath, h0]
  change (y < tagValue (rawV f)) ↔ (fwdHit f y < bwdHit f y)
  have hv : tagValue (rawV f) = -f (firstArgmin f) := by
    unfold tagValue rawV
    dsimp only
    rw [decodePath_mk _ (LISPowerLaw.Brownian.continuous_vervaat f he)]
    change vervaat f _ = _
    rw [vervaat_reflectedArgmin_eq_endpoint_drop he, ← he, hz, zero_sub]
  rw [hv]
  constructor
  · intro h
    obtain ⟨a,b⟩ := bridgeLevel_hits_strictly_bracket_argmin_of_liveVervaat
      hz he (h := -f (firstArgmin f) - y) (by linarith) hy (by ring)
    exact a.trans b
  · intro h
    linarith [bridgeLevel_hits_strict_min_of_unique_minimum h hu.2]

include hB hi in
theorem reflected_level_integral (hφ : Measurable φ) (hψ : Measurable ψ)
    {y : ℝ} (hy : 0 < y) :
    ∫⁻ ω in {ω | y < tagValue (rawV (bridgePath (W 0) (hc 0) ω))},
      testAt φ ψ (rawV (bridgePath (W 0) (hc 0) ω))
        (tagValue (rawV (bridgePath (W 0) (hc 0) ω)) - y) ∂P =
    ∫⁻ ω, φ (rationalRawSplit 1 (stops W 1 ω)) *
      durationKernel ψ (y ^ 2 * splitLength 1 (stops W 1 ω))
        (bridgePath (W 0) (hc 0) ω) ∂P := by
  let S := scaleOuter W y
  let cs := scaleOuter_cont W hc y
  have bs := scaleOuter_brownian hB hy
  have hX := lintegral_bridgeLevel_test S cs bs (scaleOuter_indep hi y) y hy
    _ (measurable_outerTest hφ hψ y)
  rw [Measure.restrict_congr_set (reflected_event W hc hB hy)]
  refine Eq.trans ?_ (hX.trans ?_)
  · have hm := LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath (hB 0) (hc 0)
    have hE : NullMeasurableSet (bridgeLevelEvent W hc y) P :=
      hm.nullMeasurableSet_preimage (measurableSet_lt (measurable_fwdHit y) (measurable_bwdHit y))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem₀ hE, ae_restrict_of_ae (hB 0).eval_zero_ae_eq_zero,
      ae_restrict_of_ae (ae_bridgePath_firstArgmin_unique_interior (hB 0) (hc 0))]
      with ω hg h0 hu
    exact reflected_test_eq φ ψ (f := bridgePath (W 0) (hc 0) ω)
      (by simp [bridgePath, h0]) (by simp [bridgePath, h0]) hu.2 hy hg
  · apply lintegral_congr_ae
    filter_upwards [(hB 1).eval_zero_ae_eq_zero, (hB 2).eval_zero_ae_eq_zero,
      ae_rationalStoppedHitBelow_eq_hitBelow_brownian (bs 1) (cs 1) y hy,
      ae_rationalStoppedHitBelow_eq_hitBelow_brownian (bs 2) (cs 2) y hy] with ω h1 h2 a b
    let Z := stops S y ω
    let M := bridgePath (W 0) (hc 0) ω
    have hw : bridgeLevelDensity S y ω =
        if splitLength y Z < 1 then ENNReal.ofReal ((1 - splitLength y Z) ^ (-(1 / 2 : ℝ)))
        else 0 := by
      change rationalHitBelowNN Z.1 y = hitBelow (S 1 · ω) y at a
      change rationalHitBelowNN Z.2 y = hitBelow (S 2 · ω) y at b
      simp only [bridgeLevelDensity, splitLength, a, b, NNReal.coe_add]
      rfl
    obtain ⟨hl, hs⟩ := scaleOuter_split W hc ω h1 h2 hy
    change bridgeLevelDensity S y ω *
      (if 0 < splitLength y Z then φ (rationalRawSplit y Z) *
        midTest ψ (splitLength y Z) (decodePath M) else 0) = _
    rw [hw, decodePath_coe, ← hl, ← hs, durationKernel]
    change _ = φ (rationalRawSplit y Z) * (if 0 < splitLength y Z then
      (if splitLength y Z < 1 then ENNReal.ofReal ((1 - splitLength y Z) ^ (-(1/2 : ℝ)))
      else 0) * midTest ψ (splitLength y Z) M else 0)
    by_cases hp : 0 < splitLength y Z
    · rw [ite_eq_left hp, ite_eq_left hp, mul_left_comm]
    · rw [ite_eq_right hp, ite_eq_right hp, mul_zero, mul_zero]

end

end LISPowerLaw.Proofs.TagBranching

end
