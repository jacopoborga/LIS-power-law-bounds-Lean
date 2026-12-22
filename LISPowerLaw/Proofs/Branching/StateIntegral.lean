module

public import LISPowerLaw.Proofs.Branching.SampleLaw
public import LISPowerLaw.Proofs.TagBranching.FixedHeight

/-! Disintegration of one signed path against an exterior weight. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

open ExcursionRegularity

variable {k : ℕ} {Q : Measure C(I, ℝ)} [IsProbabilityMeasure Q] {h : ℝ}

theorem fst_excursion (hQ : IsBrownianExcursion id Q) :
    IsBrownianExcursion Prod.fst (Q.prod (volume : Measure I)) :=
  excursion_transport measurable_id hQ measurable_fst (by rw [Measure.map_id]; exact measurePreserving_fst.map_eq)

theorem pair_factor (hQ : IsBrownianExcursion id Q) (hh : 0 ≤ h)
    (F : (I → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (W : C(I, ℝ) × I → ℝ≥0∞) (hW : Measurable W)
    (hz : ∀ z, ¬live z.1 z.2 h → W z = 0)
    (hinv : ∀ f g t v, SameOutside f g t v h → W (f,t) = W (g,v)) :
    ∫⁻ z, F (childPath z.1 z.2 h) * W z ∂Q.prod (volume : Measure I) =
      (∫⁻ f, F f ∂Q) * ∫⁻ z, W z ∂Q.prod (volume : Measure I) := by
  let P := Q.prod (volume : Measure I)
  have he := fst_excursion hQ
  have hem : ∀ t : I, Measurable fun z : C(I, ℝ) × I => z.1 t :=
    fun t => (continuous_eval_const t).measurable.comp measurable_fst
  have hu : HasLaw Prod.snd (volume : Measure I) P := measurePreserving_snd.hasLaw
  have hi : IndepFun (fun z : C(I, ℝ) × I => ⇑z.1) Prod.snd P :=
    indepFun_prod (measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable)
      measurable_id
  obtain ⟨ψ,hψ,heq⟩ := factor_outside h W hW hinv
  have hraw : Measurable (fun f : C(I, ℝ) => F f) :=
    hF.comp (measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable)
  have horig : (∫⁻ z, F z.1 ∂P) = ∫⁻ f, F f ∂Q := by
    rw [← lintegral_map hraw measurable_fst, (measurePreserving_fst
      (μ := Q) (ν := (volume : Measure I))).map_eq]
  rcases hh.eq_or_lt with he0 | hp
  · subst h
    let c := ψ (0,1,fun _ => 0)
    have ha : ∀ᵐ z ∂P, W z = c ∧ childPath z.1 z.2 0 = ⇑z.1 := by
      filter_upwards [ae_uniformTag_interior Prod.snd hu,ae_excursion_endpoints_zero _ he,
        ae_pos_interior _ hem he] with z ht hend hpos
      have hpos' : ∀ x : I, x ∈ Set.Ioo (0 : I) 1 → 0 < z.1 x :=
        fun x hx => hpos x hx.1 hx.2
      refine ⟨?_,congrArg Prod.fst (childPair_zero_eq_original _ _ ht hpos')⟩
      rw [heq _ _ ⟨ht,hpos' _ ht⟩,outside_zero_eq_fullCell _ _ ht hend.1 hend.2 hpos']
    have hw : (∫⁻ z, W z ∂P) = c := by
      rw [lintegral_congr_ae (show W =ᵐ[P] fun _ => c from ha.mono fun _ hz' => hz'.1)]
      simp
    rw [hw,← horig,← lintegral_mul_const _ (show Measurable (fun z : C(I, ℝ) × I => F z.1) from hraw.comp measurable_fst)]
    apply lintegral_congr_ae
    filter_upwards [ha] with z hz'
    simp only [hz'.1,hz'.2]
  let S := {z : C(I, ℝ) × I | h < z.1 z.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_eval.measurable
  have haux (G : C(I, ℝ) × I → ℝ≥0∞) :
      (∫⁻ z, G z * W z ∂P) = ∫⁻ z in S, G z * ψ (outside z.1 z.2 h) ∂P := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards [ae_uniformTag_interior Prod.snd hu] with z ht
    by_cases hx : z ∈ S
    · rw [Set.indicator_of_mem hx, heq _ _ ⟨ht,hx⟩]
    · rw [Set.indicator_of_notMem hx,hz z (fun hh' => hx hh'.2),mul_zero]
  have hw := haux (fun _ => 1)
  simp only [one_mul] at hw
  rw [haux (fun z => F (childPath z.1 z.2 h)),hw,← horig]
  exact lintegral_child_mul_outside P Prod.fst Prod.snd hem he hu hi h hp
    (fun z => F z.1) (hF.comp measurable_fst) ψ hψ

def Xstate (h : ℝ) (i : Fin k) (x : Sample k) := state x.1.1 x.2 (x.1.2 i) h

theorem meas_Xstate (h : ℝ) (i : Fin k) : Measurable (Xstate h i) :=
  meas_state measurable_fst.fst measurable_snd ((measurable_pi_apply i).comp measurable_fst.snd) h

theorem state_slice (hQ : IsBrownianExcursion id Q) (p : I) (hh : 0 ≤ h)
    (i : Fin k) (u : Fin k → I) (W : Sample k → ℝ≥0∞) (hW : Measurable W)
    (hz : ∀ x, ¬live x.1.1 (x.1.2 i) h → W x = 0)
    (hinv : ∀ x y, Move i h x y → W x = W y)
    (φ : SignedPath → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, ∫⁻ s, φ (Xstate h i (plug i u z s)) * W (plug i u z s) ∂markLaw p
      ∂Q.prod (volume : Measure I) =
    (∫⁻ w, φ w ∂signedLaw Q p) *
      ∫⁻ z, ∫⁻ s, W (plug i u z s) ∂markLaw p ∂Q.prod (volume : Measure I) := by
  let V := fun z => ∫⁻ s, W (plug i u z s) ∂markLaw p
  have hV : Measurable V := (hW.comp (meas_plug i u)).lintegral_prod_right'
  have hzero (z : C(I, ℝ) × I) (hl : ¬live z.1 z.2 h) (s : Marks) :
      W (plug i u z s) = 0 := hz _ (by simpa only [plug,Function.update_self] using hl)
  have hvz (z : C(I, ℝ) × I) (hl : ¬live z.1 z.2 h) : V z = 0 := by
    simp only [V,hzero z hl,lintegral_zero]
  have hmove (f g : C(I, ℝ)) (t v : I) (d : SameOutside f g t v h) :
      V (f,t) = V (g,v) := by
    apply lintegral_congr
    intro s
    apply hinv
    refine ⟨by simpa only [plug,Function.update_self] using d,Set.eqOn_refl _ _,?_⟩
    intro j hj
    simp [plug,hj]
  let G := fun z : C(I, ℝ) × Marks => φ (full z.1 z.2)
  have hG : Measurable G := hφ.comp (meas_full measurable_fst measurable_snd)
  obtain ⟨F,hF,hFG⟩ := raw_factor (hG.lintegral_prod_right' (ν := markLaw p))
  have havg : (∫⁻ w, φ w ∂signedLaw Q p) = ∫⁻ f, F f ∂Q := by
    rw [signedLaw,lintegral_map hφ (meas_full measurable_fst measurable_snd),
      lintegral_prod _ hG.aemeasurable]
    exact lintegral_congr hFG
  rw [havg,← pair_factor hQ hh F hF V hV hvz hmove]
  have he := fst_excursion hQ
  have hem : ∀ t : I, Measurable fun z : C(I, ℝ) × I => z.1 t :=
    fun t => (continuous_eval_const t).measurable.comp measurable_fst
  apply lintegral_congr_ae
  filter_upwards [ae_dense_localMin _ hem he,Regularity.ae_localMin_strict_distinct hem he]
    with z hd hr
  by_cases ht : live z.1 z.2 h
  · have hw : Measurable (fun s => W (plug i u z s)) :=
      (hW.comp (meas_plug i u)).comp measurable_prodMk_left
    have hinv' (s r : Marks) (hs : Set.EqOn s r (external z.1 z.2 h)) :
        W (plug i u z s) = W (plug i u z r) := by
      apply hinv
      refine ⟨?_,?_,fun _ _ => rfl⟩
      · simp only [plug, Function.update_self]
        exact ⟨ht,ht,rfl,Set.eqOn_refl _ _⟩
      · simpa only [plug, Function.update_self] using hs
    have hc : childPath z.1 z.2 h = ⇑(subPath z.1 _ _ ht.width h) :=
      childPath_eq_subExcursion _ _ _ ht.width
    rw [hc,← hFG]
    simpa only [Xstate,plug,Function.update_self,V,G] using
      lintegral_child_signs p ht hd hr _ hw hinv' φ hφ
  · simp only [hzero z ht,mul_zero,lintegral_zero,hvz z ht]

theorem state_integral (hQ : IsBrownianExcursion id Q) (p : I) (hh : 0 ≤ h)
    (i : Fin k) (W : Sample k → ℝ≥0∞) (hW : Measurable W)
    (hz : ∀ x, ¬live x.1.1 (x.1.2 i) h → W x = 0)
    (hinv : ∀ x y, Move i h x y → W x = W y)
    (φ : SignedPath → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (Xstate h i x) * W x ∂sampleLaw Q p k =
      (∫⁻ w, φ w ∂signedLaw Q p) * ∫⁻ x, W x ∂sampleLaw Q p k := by
  have hm : Measurable (fun x => φ (Xstate h i x) * W x) := (hφ.comp (meas_Xstate h i)).mul hW
  have he := lintegral_sample Q p i W hW
  have hm' : Measurable fun u => ∫⁻ z, ∫⁻ s, W (plug i u z s) ∂markLaw p
      ∂Q.prod (volume : Measure I) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    apply Measurable.lintegral_prod_right
    exact hW.comp (by unfold plug; fun_prop)
  rw [lintegral_sample Q p i _ hm,he,← lintegral_const_mul _ hm']
  exact lintegral_congr fun u => state_slice hQ p hh i u W hW hz hinv φ hφ

end

end LISPowerLaw.Proofs.Branching

end
