module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureSkeletonIntegral

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open Classical
open scoped unitInterval ENNReal NNReal

noncomputable def rationalLevelMeasure (f : ℚ≥0 → ℝ) :
    Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) :=
  Measure.map (rationalLevelJumpData f) <| volume.withDensity (fun a : ℝ =>
    if 0 < a ∧ 0 < (rationalPassageRightValue f a).toReal -
        (rationalPassageLeftValue f a).toReal then
      1 / ENNReal.ofReal
        (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ)
    else 0)

/-- The measure encoded by the rational level construction integrates weights by its defining
inverse-jump-size level formula. -/
theorem rationalLevelMeasure_lintegral (f : ℚ≥0 → ℝ)
    (g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂rationalLevelMeasure f =
      ∫⁻ a : ℝ, if 0 < a ∧ 0 <
          (rationalPassageRightValue f a).toReal -
            (rationalPassageLeftValue f a).toReal then
        g (rationalLevelJumpData f a) /
          ENNReal.ofReal (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ)
        else 0 ∂volume := by
  have hsize : Measurable (fun a : ℝ => ENNReal.ofReal
      (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ)) := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_subtypeVal.comp
        (measurable_snd.comp (measurable_rationalLevelJumpData_joint.comp
          (measurable_const.prodMk measurable_id))))
  have hactive : MeasurableSet {a : ℝ | 0 < a ∧ 0 <
      (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal} := by
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const
        (measurable_rationalPassageJumpSize_joint.comp
          (measurable_const.prodMk measurable_id)))
  have hdensity : Measurable (fun a : ℝ => if 0 < a ∧ 0 <
      (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal then
      1 / ENNReal.ofReal (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ) else 0) :=
    Measurable.ite hactive (measurable_const.div hsize) measurable_const
  have hdata : Measurable (rationalLevelJumpData f) :=
    measurable_rationalLevelJumpData_joint.comp
      (measurable_const.prodMk measurable_id)
  calc
    ∫⁻ z, g z ∂rationalLevelMeasure f =
        ∫⁻ a, g (rationalLevelJumpData f a) ∂volume.withDensity
          (fun a : ℝ => if 0 < a ∧ 0 <
            (rationalPassageRightValue f a).toReal -
              (rationalPassageLeftValue f a).toReal then
            1 / ENNReal.ofReal (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ)
          else 0) := by
          rw [rationalLevelMeasure, lintegral_map hg hdata]
    _ = ∫⁻ a, (if 0 < a ∧ 0 <
          (rationalPassageRightValue f a).toReal -
            (rationalPassageLeftValue f a).toReal then
          1 / ENNReal.ofReal (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ)
          else 0) * g (rationalLevelJumpData f a) ∂volume :=
          lintegral_withDensity_eq_lintegral_mul volume hdensity (hg.comp hdata)
    _ = ∫⁻ a, if 0 < a ∧ 0 <
          (rationalPassageRightValue f a).toReal -
            (rationalPassageLeftValue f a).toReal then
          g (rationalLevelJumpData f a) /
            ENNReal.ofReal (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ)
          else 0 ∂volume := by
          apply lintegral_congr_ae
          filter_upwards [] with a
          by_cases ha : 0 < a ∧ 0 < (rationalPassageRightValue f a).toReal -
              (rationalPassageLeftValue f a).toReal
          · simp [ha, div_eq_mul_inv, mul_comm]
          · have hnot : ¬ (0 < a ∧
                (rationalPassageLeftValue f a).toReal < (rationalPassageRightValue f a).toReal) := by
              simpa using ha
            simp [hnot]

/-- A measurable evaluation of the rational-level measure is a measurable function of the
skeleton. -/
theorem measurable_rationalLevelMeasure (s : Set (ℝ≥0 × Set.Ioi (0 : ℝ)))
    (hs : MeasurableSet s) :
    Measurable (fun f : ℚ≥0 → ℝ => rationalLevelMeasure f s) := by
  have hg : Measurable (s.indicator fun _ : ℝ≥0 × Set.Ioi (0 : ℝ) => (1 : ℝ≥0∞)) :=
    Measurable.ite hs measurable_const measurable_const
  convert measurable_rationalLevelJumpMeasureIntegral _ hg using 1
  funext f
  rw [← rationalLevelMeasure_lintegral f _ hg]
  simp [MeasureTheory.lintegral_indicator hs]

/-- On increasing right-continuous paths, the rational-level measure is the path jump measure. -/
theorem rationalLevelMeasure_eq_pathJumpMeasure (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s) :
    rationalLevelMeasure (fun q => x q) = pathJumpMeasure x := by
  apply Measure.ext
  intro s hs
  have h := pathJumpMeasure_lintegral_eq_rationalLevelIntegral x hx h0 hcont
    (s.indicator fun _ => 1)
  have hg : Measurable (s.indicator fun _ : ℝ≥0 × Set.Ioi (0 : ℝ) => (1 : ℝ≥0∞)) :=
    Measurable.ite hs measurable_const measurable_const
  calc
    rationalLevelMeasure (fun q => x q) s =
        ∫⁻ z, s.indicator (fun _ => 1) z ∂rationalLevelMeasure (fun q => x q) := by
          simp [MeasureTheory.lintegral_indicator hs]
    _ = ∫⁻ a : ℝ, if 0 < a ∧ 0 <
        (rationalPassageRightValue (fun q => x q) a).toReal -
          (rationalPassageLeftValue (fun q => x q) a).toReal then
        s.indicator (fun _ => 1) (rationalLevelJumpData (fun q => x q) a) /
          ENNReal.ofReal (((rationalLevelJumpData (fun q => x q) a).2 : Set.Ioi (0 : ℝ)) : ℝ)
        else 0 ∂volume := rationalLevelMeasure_lintegral _ _ hg
    _ = (pathJumpMeasure x) s := by
      simpa [MeasureTheory.lintegral_indicator hs] using h

/-- A subordinator's jump measure is a.e. measurable, via the measurable measure-valued map on
its rational skeleton. -/
theorem IsSubordinatorLM.aemeasurable_pathJumpMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) :
    AEMeasurable (fun ω => pathJumpMeasure (fun t => X t ω)) P := by
  have hmeas : Measurable (fun f : ℚ≥0 → ℝ => rationalLevelMeasure f) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact measurable_rationalLevelMeasure s hs
  let S : Ω → (ℚ≥0 → ℝ) := fun ω q => X q ω
  have hskel : AEMeasurable S P := IsSubordinatorLM.aemeasurable_ratSkeleton hX
  have hmap : AEMeasurable (fun ω => rationalLevelMeasure (S ω)) P :=
    hmeas.aemeasurable.comp_aemeasurable hskel
  have heq : (fun ω => rationalLevelMeasure (S ω)) =ᵐ[P]
      (fun ω => pathJumpMeasure (fun t => X t ω)) := by
    filter_upwards [hX.2.1] with ω hω
    exact rationalLevelMeasure_eq_pathJumpMeasure (fun t => X t ω)
      hω.2.1 hω.1 hω.2.2
  exact hmap.congr heq

/-- The law of the entire path jump measure is determined by the Lévy measure. -/
theorem IsSubordinatorLM.hasLaw_pathJumpMeasure_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν) :
    HasLaw (fun ω => pathJumpMeasure (fun t => X t ω))
      (P'.map fun ω => pathJumpMeasure (fun t => Y t ω)) P := by
  let F : (ℚ≥0 → ℝ) → Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) := rationalLevelMeasure
  have hF : Measurable F := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact measurable_rationalLevelMeasure s hs
  have hskel := IsSubordinatorLM.hasLaw_ratSkeleton_statistic_of_same_levy hX hY F hF
  have hXeq : (fun ω => F (fun q => X q ω)) =ᵐ[P]
      (fun ω => pathJumpMeasure (fun t => X t ω)) := by
    filter_upwards [hX.2.1] with ω hω
    exact rationalLevelMeasure_eq_pathJumpMeasure (fun t => X t ω)
      hω.2.1 hω.1 hω.2.2
  have hYeq : (fun ω => F (fun q => Y q ω)) =ᵐ[P']
      (fun ω => pathJumpMeasure (fun t => Y t ω)) := by
    filter_upwards [hY.2.1] with ω hω
    exact rationalLevelMeasure_eq_pathJumpMeasure (fun t => Y t ω)
      hω.2.1 hω.1 hω.2.2
  have hstat := hskel.congr hXeq.symm
  refine ⟨IsSubordinatorLM.aemeasurable_pathJumpMeasure hX, ?_⟩
  calc
    P.map (fun ω => pathJumpMeasure (fun t => X t ω)) =
        P'.map (fun ω => F (fun q => Y q ω)) := hstat.2
    _ = P'.map (fun ω => pathJumpMeasure (fun t => Y t ω)) :=
      Measure.map_congr hYeq

end LISPowerLaw.Proofs.Subordinator

end
