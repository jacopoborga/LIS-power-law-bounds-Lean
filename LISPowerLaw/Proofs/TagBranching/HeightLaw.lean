module

public import LISPowerLaw.Proofs.TagBranching.DurationShape
public import LISPowerLaw.Proofs.TagBranching.ExcursionTagLaw

/-! Transport the joint height integral through the Vervaat law, reflect each height interval,
and separate child tests from arbitrary height and outside tests. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lift_brownian_triple (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (B · ω))
    (hb : IsBrownianReal B P) :
    let W := fun (i : Fin 3) t (ω : Fin 3 → Ω) => B t (ω i)
    let Q := Measure.pi (fun _ : Fin 3 => P)
    (∀ i, IsBrownianReal (W i) Q) ∧ iIndepFun (fun i ω t => W i t ω) Q := by
  constructor
  · intro i
    exact ⟨⟨fun J => (hb.hasLaw J).comp (measurePreserving_eval
      (fun _ : Fin 3 => P) i).hasLaw⟩, Eventually.of_forall fun ω => hc (ω i)⟩
  · have hm : AEMeasurable (fun ω t => B t ω) P := by
      have h := aemeasurable_continuous_path_locallyCompact
        (X := fun ω t => B t ω) (fun t => hb.aemeasurable t) hc
      have hr : Measurable (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ)) :=
        measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable
      exact hr.comp_aemeasurable h
    exact iIndepFun_pi (μ := fun _ : Fin 3 => P) (X := fun _ ω t => B t ω) (fun _ => hm)

def slice (μ : Measure ChildSpace) (φ : ChildSpace → ℝ≥0∞) (ψ : OutsideSpace → ℝ≥0∞)
    (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in {z | h < tagValue z}, testAt φ (fun p => ψ p.2) z h ∂μ

omit [IsProbabilityMeasure P] in
theorem raw_slice {X : Ω → ChildSpace} (hX : AEMeasurable X P)
    {F : ChildSpace → ℝ≥0∞} (hF : Measurable F) (h : ℝ) :
    ∫⁻ z in {z | h < tagValue z}, F z ∂P.map X =
      ∫⁻ ω in {ω | h < tagValue (X ω)}, F (X ω) ∂P := by
  have hm : MeasurableSet {z | h < tagValue z} := measurableSet_lt measurable_const measurable_tagValue
  have hs : NullMeasurableSet {ω | h < tagValue (X ω)} P := hX.nullMeasurableSet_preimage hm
  rw [← lintegral_indicator hm, lintegral_map' (hF.indicator hm).aemeasurable hX,
    ← lintegral_indicator₀ hs]
  apply lintegral_congr
  intro ω
  by_cases hh : h < tagValue (X ω) <;> simp [Set.indicator, hh]

theorem height_swap (μ : Measure ChildSpace) [SFinite μ] (F : ChildSpace → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ z in {z | h < tagValue z}, F z h ∂μ =
      ∫⁻ z, ∫⁻ h in Set.Ioo (0 : ℝ) (tagValue z), F z h ∂volume ∂μ := by
  let G : ℝ → ChildSpace → ℝ≥0∞ := fun h => {z | h < tagValue z}.indicator (fun z => F z h)
  have hm : Measurable (Function.uncurry G) := by
    change Measurable ({p : ℝ × ChildSpace | p.1 < tagValue p.2}.indicator (fun p => F p.2 p.1))
    exact (hF.comp measurable_swap).indicator
      (measurableSet_lt measurable_fst (measurable_tagValue.comp measurable_snd))
  have hi (h : ℝ) : ∫⁻ z in {z | h < tagValue z}, F z h ∂μ = ∫⁻ z, G h z ∂μ :=
    (lintegral_indicator (measurableSet_lt measurable_const measurable_tagValue) _).symm
  simp_rw [hi]
  rw [lintegral_lintegral_swap (f := G) hm.aemeasurable]
  apply lintegral_congr
  intro z
  have he : (fun h => G h z) = (Set.Iio (tagValue z)).indicator (F z) := by
    funext h
    by_cases hh : h < tagValue z <;> simp [G, Set.indicator, hh]
  rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm, Set.Ioi_inter_Iio]

theorem reflected_height_swap (μ : Measure ChildSpace) [SFinite μ]
    {F : ChildSpace → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ z in {z | h < tagValue z}, F z h ∂μ =
      ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ z in {z | y < tagValue z}, F z (tagValue z - y) ∂μ := by
  have hm : Measurable (fun p : ChildSpace × ℝ => (p.1, tagValue p.1 - p.2)) :=
    measurable_fst.prodMk ((measurable_tagValue.comp measurable_fst).sub measurable_snd)
  rw [height_swap μ F hF, height_swap μ (fun z y => F z (tagValue z - y)) (hF.comp hm)]
  exact (lintegral_reflect_random_height μ tagValue F hF).symm

theorem integrated_factor (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (W i · ω)) (hB : ∀ i, IsBrownianReal (W i) P)
    (hi : iIndepFun (fun i ω t => W i t ω) P)
    {φ : ChildSpace → ℝ≥0∞} {ψ : ℝ × OutsideSpace → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ z in {z | h < tagValue z}, testAt φ ψ z h
      ∂P.map (fun ω => rawV (bridgePath (W 0) (hc 0) ω)) =
    (∫⁻ ω, shapeWeight φ (stops W 1 ω) ∂P) *
      ∫⁻ ω, outsideWeight ψ (bridgePath (W 0) (hc 0) ω) ∂P := by
  have hX := measurable_rawV.comp_aemeasurable
    (LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath (hB 0) (hc 0))
  rw [reflected_height_swap _ (measurable_testAt hφ hψ)]
  refine Eq.trans ?_ (duration_shape_factor W hc hB hi hφ hψ)
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hm : Measurable (fun z => testAt φ ψ z (tagValue z - y)) :=
    (measurable_testAt hφ hψ).comp (measurable_id.prodMk (measurable_tagValue.sub measurable_const))
  exact (raw_slice hX hm y).trans (reflected_level_integral W hc hB hi hφ hψ hy)

def window (s : Set ℝ) (ψ : OutsideSpace → ℝ≥0∞) (p : ℝ × OutsideSpace) : ℝ≥0∞ :=
  s.indicator (fun _ => ψ p.2) p.1

theorem measurable_window {s : Set ℝ} (hs : MeasurableSet s)
    {ψ : OutsideSpace → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (window s ψ) := by
  classical
  change Measurable (fun p : ℝ × OutsideSpace => if p.1 ∈ s then ψ p.2 else 0)
  exact Measurable.ite (hs.preimage measurable_fst) (hψ.comp measurable_snd) measurable_const

theorem window_integral (μ : Measure ChildSpace)
    (φ : ChildSpace → ℝ≥0∞) (ψ : OutsideSpace → ℝ≥0∞) {s : Set ℝ}
    (hs : MeasurableSet s) (hp : s ⊆ Set.Ioi 0) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ z in {z | h < tagValue z}, testAt φ (window s ψ) z h ∂μ =
    ∫⁻ h in s, slice μ φ ψ h := by
  have he (h : ℝ) : (∫⁻ z in {z | h < tagValue z}, testAt φ (window s ψ) z h ∂μ) =
      s.indicator (slice μ φ ψ) h := by
    by_cases hh : h ∈ s <;> simp [slice, testAt, window, Set.indicator, hh]
  simp_rw [he]
  rw [lintegral_indicator hs, Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left hp]

theorem excursion_windows_factor (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P)
    (hind : IndepFun (fun ω t => e ω t) U P) :
    ∃ (A : (ChildSpace → ℝ≥0∞) → ℝ≥0∞) (B : Set ℝ → (OutsideSpace → ℝ≥0∞) → ℝ≥0∞),
      ∀ {φ : ChildSpace → ℝ≥0∞} {ψ : OutsideSpace → ℝ≥0∞} {s : Set ℝ},
      Measurable φ → Measurable ψ → MeasurableSet s → s ⊆ Set.Ioi 0 →
      (∫⁻ h in s, slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ ψ h) = A φ * B s ψ := by
  obtain ⟨Ω', m, Q, W, hc, hQ, hb, heq⟩ :=
    excursion_tag_law_eq_vervaat_reflected_argmin P e U he hU hind
  let V := fun (i : Fin 3) t (ω : Fin 3 → Ω') => W t (ω i)
  let R := Measure.pi (fun _ : Fin 3 => Q)
  have cv : ∀ i ω, Continuous (V i · ω) := fun i ω => hc (ω i)
  obtain ⟨bv, iv⟩ := lift_brownian_triple W hc hb
  have hmap : P.map (fun ω => ((e ω : I → ℝ), U ω)) =
      R.map (fun ω => rawV (bridgePath (V 0) (cv 0) ω)) := by
    let X := fun ω => rawV (bridgePath W hc ω)
    have hm : AEMeasurable X Q := measurable_rawV.comp_aemeasurable
      (LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hb hc)
    have hpr := measurePreserving_eval (fun _ : Fin 3 => Q) 0
    exact heq.trans ((show HasLaw X (Q.map X) Q from ⟨hm, rfl⟩).comp hpr.hasLaw).map_eq.symm
  refine ⟨fun φ => ∫⁻ ω, shapeWeight φ (stops V 1 ω) ∂R,
    fun s ψ => ∫⁻ ω, outsideWeight (window s ψ) (bridgePath (V 0) (cv 0) ω) ∂R, ?_⟩
  intro φ ψ s hφ hψ hs hp
  rw [hmap, ← window_integral _ φ ψ hs hp]
  exact integrated_factor V cv bv iv hφ (measurable_window hs hψ)

end

end LISPowerLaw.Proofs.TagBranching

end
