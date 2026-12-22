module

public import LISPowerLaw.Proofs.TagBranching.FixedHeight
public import LISPowerLaw.Proofs.TagBranching.OutsideData

/-! Recover strict lower stopping events at any live upper level. The clipped continuous path
and an interior anchor determine every lower observation, including irrational cutoffs. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


abbrev PastSpace := (I → ℝ) × (Set.Ici (0 : ℚ) → I × I)

def cellEnds (f : C(I, ℝ)) (t : I) (a : ℝ) : I × I :=
  (sInf (cellOf f t a), sSup (cellOf f t a))

theorem measurable_cellEnds (a : ℝ) :
    Measurable (fun z : C(I, ℝ) × I => cellEnds z.1 z.2 a) := by
  let S := {z : C(I, ℝ) × I | z.2 ∈ Set.Ioo (0 : I) 1 ∧ a < z.1 z.2}
  let O := fun z : C(I, ℝ) × I => rationalOutsideProxy (z.1,z.2,a)
  let p := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hs : MeasurableSet S := by
    change MeasurableSet ((Prod.snd ⁻¹' Set.Ioo (0 : I) 1) ∩
      {z : C(I, ℝ) × I | a < z.1 z.2})
    exact (measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_lt measurable_const continuous_eval.measurable)
  have ho : Measurable O := measurable_rationalOutsideProxy.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hp : Measurable p := continuous_projIcc.measurable
  classical
  have he : (fun z : C(I, ℝ) × I => cellEnds z.1 z.2 a) =
      fun z => if z ∈ S then (p (O z).1, p (O z).2.1)
        else (sInf (∅ : Set I), sSup (∅ : Set I)) := by
    funext z
    split
    · next h =>
        have ht : z.2 ∈ Set.Ioo (0 : I) 1 ∧ a < z.1 z.2 := h
        unfold O
        rw [rationalOutsideProxy_eq_outside_of_active _ _ _ ht.1 ht.2]
        dsimp only [cellEnds, p, outside, cellLo, cellHi]
        rw [Set.projIcc_of_mem zero_le_one (sInf (cellOf z.1 z.2 a)).property,
          Set.projIcc_of_mem zero_le_one (sSup (cellOf z.1 z.2 a)).property]
    · next h =>
        have hd : z.2 ∉ Set.Ioo (0 : I) 1 ∨ z.1 z.2 ≤ a := by
          by_cases ht : z.2 ∈ Set.Ioo (0 : I) 1
          · exact .inr (not_lt.mp fun hh => h ⟨ht,hh⟩)
          · exact .inl ht
        rw [cellEnds, cellOf_eq_empty_of_not_superlevel hd]
  rw [he]
  exact Measurable.ite hs ((hp.comp ho.fst).prodMk (hp.comp ho.snd.fst)) measurable_const

def pastView (f : C(I, ℝ)) (t : I) (a : ℝ) : PastSpace :=
  (fun v => min (f v) a, fun q => cellEnds f t (min ((q : ℚ) : ℝ) a))

theorem measurable_pastView (a : ℝ) :
    Measurable (fun z : C(I, ℝ) × I => pastView z.1 z.2 a) :=
  (measurable_pi_iff.mpr fun v =>
    ((continuous_eval_const v).measurable.comp measurable_fst).min measurable_const).prodMk
      (measurable_pi_iff.mpr fun q => measurable_cellEnds (min ((q : ℚ) : ℝ) a))

def lowerView (h a : ℝ) (x : OutsideSpace) : PastSpace :=
  pastView (decodePath (fun u => min (x.2.2 u) h)) (outsideAnchor x) a

theorem measurable_lowerView (h a : ℝ) : Measurable (lowerView h a) := by
  have hm : Measurable (fun x : OutsideSpace => fun u => min (x.2.2 u) h) :=
    measurable_pi_iff.mpr fun u => ((measurable_pi_apply u).comp measurable_snd.snd).min
      measurable_const
  have ha : Measurable outsideAnchor := by unfold outsideAnchor; fun_prop
  exact (measurable_pastView a).comp ((measurable_decodePath.comp hm).prodMk ha)

theorem lowerView_eq {f : C(I, ℝ)} {t : I} {a h : ℝ} (ha : a < h)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hl : h < f t) :
    lowerView h a (outside f t h) = pastView f t a := by
  have he : (fun u => min ((outside f t h).2.2 u) h) = (clippedPath f h : I → ℝ) :=
    clipped_outside_path_eq f t h
  rw [lowerView, he, decodePath_coe]
  apply Prod.ext
  · funext v
    change min (min (f v) h) a = min (f v) a
    rw [min_assoc, min_eq_right ha.le]
  · funext q
    dsimp only [pastView, cellEnds]
    rw [cellOf_outsideAnchor_clipped_eq f t h _ ht hl ((min_le_right _ _).trans_lt ha)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (τ : Ω → ℝ) (hτ0 : ∀ ω, 0 ≤ τ ω) (A : Set Ω)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[oneTagPast e U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))

include hAτ hτ0 in
theorem aemeasurable_stop_on (hm : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) P) (hA : MeasurableSet A) :
    AEMeasurable τ (P.restrict A) := by
  apply NullMeasurable.aemeasurable
  change @NullMeasurable Ω ℝ _ (borel ℝ) τ (P.restrict A)
  rw [borel_eq_generateFrom_Iic ℝ]
  apply nullMeasurable_generateFrom
  rintro _ ⟨a,rfl⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨S,hS,he⟩ := MeasurableSpace.measurableSet_comap.mp (hAτ a ha)
    have hp := ((ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk hU.aemeasurable)
    have hv : AEMeasurable (fun ω => pastView (e ω) (U ω) a) (P.restrict A) :=
      (measurable_pastView a).comp_aemeasurable hp.restrict
    apply (hv.nullMeasurableSet_preimage hS).congr
    change (fun ω => pastView (e ω) (U ω) a) ⁻¹' S = A ∩ {ω | τ ω ≤ a} at he
    rw [he]
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact and_iff_right hω
  · have he : τ ⁻¹' Set.Iic a = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω => ha ((hτ0 ω).trans hω)
    rw [he]
    exact nullMeasurableSet_empty

omit [MeasurableSpace Ω] in
include hAτ hτ0 in
theorem strict_event_outside (a h : ℝ) (ha : a ≤ h) :
    ∃ S : Set OutsideSpace, MeasurableSet S ∧
      ∀ ω, U ω ∈ Set.Ioo (0 : I) 1 → h < e ω (U ω) →
      (outside (e ω) (U ω) h ∈ S ↔ ω ∈ A ∧ τ ω < a) := by
  let J := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < a}
  have hrep : ∀ q : J, ∃ S : Set PastSpace, MeasurableSet S ∧
      (fun ω => pastView (e ω) (U ω) (q.val : ℝ)) ⁻¹' S =
        A ∩ {ω | τ ω ≤ (q.val : ℝ)} :=
    fun q => MeasurableSpace.measurableSet_comap.mp (hAτ _ q.property.1)
  choose S hs he using hrep
  refine ⟨⋃ q : J, lowerView h (q.val : ℝ) ⁻¹' S q,
    MeasurableSet.iUnion fun q => (hs q).preimage (measurable_lowerView _ _), ?_⟩
  intro ω ht hl
  have hiff (q : J) : outside (e ω) (U ω) h ∈ lowerView h (q.val : ℝ) ⁻¹' S q ↔
      ω ∈ A ∧ τ ω ≤ (q.val : ℝ) := by
    rw [Set.mem_preimage, lowerView_eq (q.property.2.trans_le ha) ht hl]
    exact Set.ext_iff.mp (he q) ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨((hiff q).mp hq).1, ((hiff q).mp hq).2.trans_lt q.property.2⟩
  · rintro ⟨hω,hw⟩
    obtain ⟨q,hq,hqa⟩ := exists_rat_btwn hw
    let j : J := ⟨q,(hτ0 ω).trans hq.le,hqa⟩
    exact ⟨j, (hiff j).mpr ⟨hω,hq.le⟩⟩

variable [IsProbabilityMeasure P]

include hAτ hτ0 in
theorem interval_branching (hm : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P)
    (hi : IndepFun (fun ω t => e ω t) U P) (hA : MeasurableSet A)
    (a b : ℝ) (hab : a ≤ b) (hb : 0 < b)
    {φ : ChildSpace → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω in τ ⁻¹' Set.Ico a b, liveProduct (e ω) (U ω) b φ (fun _ => 1) ∂P.restrict A =
    (∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P) *
      ∫⁻ ω in τ ⁻¹' Set.Ico a b, liveProduct (e ω) (U ω) b (fun _ => 1) (fun _ => 1)
        ∂P.restrict A := by
  obtain ⟨S,hs,hS⟩ := strict_event_outside e U τ hτ0 A hAτ a b hab
  obtain ⟨T,ht,hT⟩ := strict_event_outside e U τ hτ0 A hAτ b b le_rfl
  let ψ : OutsideSpace → ℝ≥0∞ := (T \ S).indicator (fun _ => 1)
  have hψ : Measurable ψ := measurable_const.indicator (ht.diff hs)
  let E := {ω | b < e ω (U ω)}
  have hE : NullMeasurableSet E P := nullMeasurableSet_liveTag e U b
    ((ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk hU.aemeasurable)
  have hD := (aemeasurable_stop_on e U τ hτ0 A hAτ hm hU hA).nullMeasurableSet_preimage
    (measurableSet_Ico (a := a) (b := b))
  have hD' := (nullMeasurableSet_restrict hA.nullMeasurableSet).mp hD
  have htest (f : ChildSpace → ℝ≥0∞) :
      ∫⁻ ω in τ ⁻¹' Set.Ico a b, liveProduct (e ω) (U ω) b f (fun _ => 1) ∂P.restrict A =
      ∫⁻ ω in E, f (childPath (e ω) (U ω) b, childTag (e ω) (U ω) b) *
        ψ (outside (e ω) (U ω) b) ∂P := by
    rw [Measure.restrict_restrict₀ hD, ← lintegral_indicator₀ hD', ← lintegral_indicator₀ hE]
    apply lintegral_congr_ae
    filter_upwards [ae_uniformTag_interior U hU] with ω hu
    by_cases hl : b < e ω (U ω)
    · have hiff : outside (e ω) (U ω) b ∈ T \ S ↔ ω ∈ τ ⁻¹' Set.Ico a b ∩ A := by
        rw [Set.mem_sdiff, hT ω hu hl, hS ω hu hl]
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, ← not_lt (a := τ ω) (b := a)]
        tauto
      by_cases hw : ω ∈ τ ⁻¹' Set.Ico a b ∩ A
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show ω ∈ E from hl),
          liveProduct, ite_eq_left hl, show ψ (outside (e ω) (U ω) b) = 1 from
            Set.indicator_of_mem (hiff.mpr hw) _]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem (show ω ∈ E from hl),
          show ψ (outside (e ω) (U ω) b) = 0 from
            Set.indicator_of_notMem (mt hiff.mp hw) _, mul_zero]
    · simp [Set.indicator, E, liveProduct, hl]
  rw [htest, htest, lintegral_child_mul_outside P e U hm he hU hi b hb φ hφ ψ hψ]
  simp only [one_mul, E]

end

end LISPowerLaw.Proofs.TagBranching

end
