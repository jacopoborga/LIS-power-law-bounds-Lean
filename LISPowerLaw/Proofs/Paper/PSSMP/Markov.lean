module

public import LISPowerLaw.Proofs.Paper.PSSMP.Branching

/-! Test the history and one future coordinate jointly. A cut at height zero has
constant history. At positive height split according to survival, using the joint
branching formula on the live event and the zero path on its complement. Finally
specialize the test to rectangles and push the identity onto coordinate space. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.PSSMP

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TagBranching
open scoped unitInterval ENNReal NNReal

def history (s : ℝ≥0) (w : ℝ≥0 → ℝ≥0) (v : Set.Iic s) : ℝ≥0 := w v

theorem measurable_history (s : ℝ≥0) : Measurable (history s) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem scaled_zero_mass (z : ChildSpace) (t : ℝ≥0) : scaled 0 z t = 0 := by
  simp [scaled]

theorem scaled_dead (x s : ℝ≥0) {e : C(I, ℝ)} {u : I}
    (hf : Lamperti.IsLampertiPath (taggedFragmentLength e u) (e u))
    (hd : ¬height x s < e u) :
    scaled x (⇑e, u) s = 0 := by
  have hz := le_antisymm (not_lt.mp (mt (hf.pos_iff _ (height_nonneg x s)).mp hd))
    (hf.nonneg _)
  simp [scaled_apply, hz]

theorem scaled_initial (x s : ℝ≥0) {e : C(I, ℝ)} {u : I}
    (hf : Lamperti.IsLampertiPath (taggedFragmentLength e u) (e u))
    (hs : height x s = 0) :
    history s (scaled x (⇑e, u)) = (fun _ => x) ∧ scaled x (⇑e, u) s = x ∧
      ∀ t, scaled x (⇑e, u) (s + t) = scaled x (⇑e, u) t := by
  have hstart (v : ℝ≥0) (hv : v ≤ s) : scaled x (⇑e, u) v = x := by
    have hv0 := le_antisymm ((height_mono x hv).trans_eq hs) (height_nonneg x v)
    simp [scaled_apply, hv0, hf.zero]
  refine ⟨funext fun v => hstart v v.property, hstart s le_rfl, ?_⟩
  intro t
  rw [scaled_apply, height_add, hs, zero_add, scaled_apply]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (hm : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hi : IndepFun (fun ω t => e ω t) U P)

include hm he hU hi in
theorem markov_live (x s t : ℝ≥0) (hs : 0 < height x s)
    (g : (Set.Iic s → ℝ≥0) × ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
    let W := fun ω => scaled x (sample e U ω)
    let S := {ω | height x s < e ω (U ω)}
    (∫⁻ ω in S, g (history s (W ω), W ω (s + t)) ∂P) =
      ∫⁻ ω in S, ∫⁻ z, g (history s (W ω), scaled (W ω s) z t)
        ∂P.map (sample e U) ∂P := by
  intro W S
  obtain ⟨H, hH, hrec⟩ := exists_outside_history x s
  let v : Set.Iic s := ⟨s, le_rfl⟩
  let F := fun p : ChildSpace × OutsideSpace => g (H p.2, scaled (H p.2 v) p.1 t)
  have hF : Measurable F := by
    have hmass := (measurable_pi_apply v).comp (hH.comp measurable_snd :
      Measurable fun p : ChildSpace × OutsideSpace => H p.2)
    exact hg.comp ((hH.comp measurable_snd).prodMk ((measurable_pi_apply t).comp
      (measurable_scaled.comp (hmass.prodMk measurable_fst))))
  have hpair := (ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk hU.aemeasurable
  have ha := ae_active_uniformTag_on_liveTag e U (height x s) hpair hU
  have hp := ExcursionRegularity.ae_pos_interior e hm he
  refine Eq.trans ?_ ((lintegral_joint_child P e U hm he hU hi _ hs F hF).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ha, hp.filter_mono (ae_mono Measure.restrict_le_self)] with ω hω hpos
    have hf := scaled_future x s t (e ω) (U ω) (fun a h => hpos a h.1 h.2) hω.1 hω.2
    simp only [F, W, sample, hrec _ _ hω.1 hω.2, hf]
    rfl
  · apply lintegral_congr_ae
    filter_upwards [ha] with ω hω
    simp only [F, hrec _ _ hω.1 hω.2]
    rfl

include hm he hU hi in
theorem markov_test (x s t : ℝ≥0)
    (g : (Set.Iic s → ℝ≥0) × ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
    let W := fun ω => scaled x (sample e U ω)
    (∫⁻ ω, g (history s (W ω), W ω (s + t)) ∂P) =
      ∫⁻ ω, ∫⁻ z, g (history s (W ω), scaled (W ω s) z t)
        ∂P.map (sample e U) ∂P := by
  intro W
  have hZ : AEMeasurable (sample e U) P := aemeasurable_rawPathTag_of_uniformTag e U hm hU
  have : IsProbabilityMeasure (P.map (sample e U)) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hp := TaggedLaw.ae_isLampertiPath_taggedFragmentLength P e U hm he hU
  rcases (height_nonneg x s).eq_or_lt with hs | hs
  · let f := fun z => g ((fun _ => x), scaled x z t)
    have hf : Measurable f := hg.comp (measurable_const.prodMk
      ((measurable_pi_apply t).comp (measurable_scaled_start x)))
    calc
      _ = ∫⁻ z, f z ∂P.map (sample e U) := by
        rw [lintegral_map' hf.aemeasurable hZ]
        apply lintegral_congr_ae
        filter_upwards [hp] with ω hω
        obtain ⟨hh, _, ht⟩ := scaled_initial x s hω hs.symm
        simp only [W, sample, hh, ht, f]
      _ = ∫⁻ _ω, (∫⁻ z, f z ∂P.map (sample e U)) ∂P := by simp
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hp] with ω hω
        obtain ⟨hh, hw, _⟩ := scaled_initial x s hω hs.symm
        simp only [W, sample, hh, hw, f]
  · have hpair := (ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk hU.aemeasurable
    have hS := nullMeasurableSet_liveTag e U (height x s) hpair
    refine (lintegral_add_compl₀ _ hS).symm.trans
      ((congrArg₂ (· + ·) (markov_live P e U hm he hU hi x s t hs g hg) ?_).trans
        (lintegral_add_compl₀ _ hS))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem₀ hS.compl,
      hp.filter_mono (ae_mono Measure.restrict_le_self)] with ω hd hω
    have hd' : ¬height x s < e ω (U ω) := hd
    have hz : W ω s = 0 := scaled_dead x s hω hd'
    have hzt : W ω (s + t) = 0 :=
      scaled_dead x _ hω (fun h => hd' ((height_mono x le_self_add).trans_lt h))
    change g (history s (W ω), W ω (s + t)) =
      ∫⁻ z, g (history s (W ω), scaled (W ω s) z t) ∂P.map (sample e U)
    simp [hz, hzt, scaled_zero_mass]

private theorem indicator_one_congr {α β : Type*} {A : Set α} {B : Set β} {a : α} {b : β}
    (h : a ∈ A ↔ b ∈ B) :
    A.indicator (1 : α → ℝ≥0∞) a = B.indicator (1 : β → ℝ≥0∞) b := by
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h.mp ha)]
    rfl
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt h.mpr ha)]

theorem rectangle_transition {s : ℝ≥0} (C : Set (Set.Iic s → ℝ≥0))
    (t : ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) (μ : Measure ChildSpace)
    (w : ℝ≥0 → ℝ≥0) :
    (∫⁻ z, (C ×ˢ B).indicator (1 : ((Set.Iic s → ℝ≥0) × ℝ≥0) → ℝ≥0∞)
      (history s w, scaled (w s) z t) ∂μ) =
    (history s ⁻¹' C).indicator (fun y => laws μ (y s) {z | z t ∈ B}) w := by
  by_cases hw : history s w ∈ C
  · rw [Set.indicator_of_mem (show w ∈ history s ⁻¹' C from hw)]
    have hm : MeasurableSet {z : ℝ≥0 → ℝ≥0 | z t ∈ B} := hB.preimage (measurable_pi_apply t)
    rw [laws, Measure.map_apply (measurable_scaled_start _) hm]
    have ht : MeasurableSet {z : ChildSpace | scaled (w s) z t ∈ B} :=
      hB.preimage ((measurable_pi_apply t).comp (measurable_scaled_start (w s)))
    refine Eq.trans ?_ (lintegral_indicator_one (μ := μ) ht)
    apply lintegral_congr
    intro z
    exact indicator_one_congr (and_iff_right hw)
  · simp [Set.indicator, Set.mem_prod, hw]

include hm he hU hi in
theorem markov_laws (x s t : ℝ≥0) (A : Set (ℝ≥0 → ℝ≥0))
    (hA : MeasurableSet[MeasurableSpace.comap (history s) inferInstance] A)
    (B : Set ℝ≥0) (hB : MeasurableSet B) :
    let Q := laws (P.map (sample e U))
    Q x (A ∩ {ω | ω (s + t) ∈ B}) = ∫⁻ ω in A, Q (ω s) {ω' | ω' t ∈ B} ∂Q x := by
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  intro Q
  have hZ : AEMeasurable (sample e U) P := aemeasurable_rawPathTag_of_uniformTag e U hm hU
  let W := fun ω => scaled x (sample e U ω)
  have hW : AEMeasurable W P := (measurable_scaled_start x).comp_aemeasurable hZ
  have hQ : Q x = P.map W := laws_sample hZ x
  have hpast := hC.preimage (measurable_history s)
  have hfuture : MeasurableSet {w : ℝ≥0 → ℝ≥0 | w (s + t) ∈ B} :=
    hB.preimage (measurable_pi_apply (s + t))
  have hK : Measurable (fun w : ℝ≥0 → ℝ≥0 => Q (w s) {z | z t ∈ B}) :=
    (measurable_laws _ _ (hB.preimage (measurable_pi_apply t))).comp (measurable_pi_apply s)
  let g := (C ×ˢ B).indicator (1 : ((Set.Iic s → ℝ≥0) × ℝ≥0) → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator (hC.prod hB)
  have hleft : Measurable ((history s ⁻¹' C ∩ {w : ℝ≥0 → ℝ≥0 | w (s + t) ∈ B}).indicator
      (1 : (ℝ≥0 → ℝ≥0) → ℝ≥0∞)) := measurable_const.indicator (hpast.inter hfuture)
  rw [← lintegral_indicator_one (hpast.inter hfuture), ← lintegral_indicator hpast,
    hQ, lintegral_map' hleft.aemeasurable hW,
    lintegral_map' (hK.indicator hpast).aemeasurable hW]
  refine Eq.trans ?_ ((markov_test P e U hm he hU hi x s t g hg).trans ?_)
  · apply lintegral_congr
    intro ω
    exact indicator_one_congr Iff.rfl
  · exact lintegral_congr fun ω => rectangle_transition C t hB _ (W ω)

end LISPowerLaw.Proofs.Paper.PSSMP

end
