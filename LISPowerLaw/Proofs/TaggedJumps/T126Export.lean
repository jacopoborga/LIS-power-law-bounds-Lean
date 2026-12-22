module

public import LISPowerLaw.Proofs.TaggedJumps.T126MarkedMeasurable
public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM
public import LISPowerLaw.Proofs.TaggedJumps.T120SubordinatorBridge
public import LISPowerLaw.Proofs.TaggedJumps.T120SubordinatorJumps
public import LISPowerLaw.Proofs.Lemma25.StrictPastLimit
public import LISPowerLaw.Proofs.PoissonTime.Core

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

private theorem ae_taggedStrictPast_eq_leftLim
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (_p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 < t},
        ENNReal.ofReal (z.2.1 : ℝ) ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).toReal) =
      Function.leftLim
        (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) t := by
  let X : ℝ≥0 → Ω → ℝ := fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal
  have hX : IsSubordinatorLM X P levyMeasureTagged :=
    taggedLampertiXi_isSubordinatorLM P e U he_meas he hU
      (hU_ind.comp measurable_fst measurable_id)
  have hreg := Regularity.ae_localMin_strict_distinct he_meas he
  have hpos := ExcursionRegularity.ae_pos_interior e he_meas he
  have htag := TagBranching.ae_tag_interior_and_positive P e U he_meas he hU
  have hfin := ae_taggedLampertiXi_finite_all P e U he_meas he hU
    (hU_ind.comp measurable_fst measurable_id)
  have hstrict := LISPowerLaw.Proofs.Lemma25.ae_subordinator_strictPast_jump_mass_eq_leftLim
    P X levyMeasureTagged hX
  filter_upwards [hreg, hpos, htag, hfin, hstrict, hX.2.1] with ω hr hp ht hf hs hpath
  intro t
  by_cases ht0 : 0 < t
  · have hmap := map_taggedMarkedJumpMeasure_eq_pathJumpMeasure (e ω) (s ω) (U ω)
      hr (fun v hv => hp v hv.1 hv.2) ht.1 hf
    let proj : (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) → ℝ≥0 × Set.Ioi (0 : ℝ) :=
      fun z => (z.1, z.2.1)
    let q : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun z =>
      if z.1 < t then ENNReal.ofReal (z.2 : ℝ) else 0
    have hq : Measurable q := by
      apply Measurable.ite
      · exact measurableSet_lt (measurable_fst) (measurable_const)
      · fun_prop
      · exact measurable_const
    have hqcomp : Measurable (q ∘ proj) := hq.comp (by fun_prop)
    have hmass :
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 < t},
          ENNReal.ofReal (z.2.1 : ℝ) ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) =
        ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 < t},
          ENNReal.ofReal (z.2 : ℝ)
            ∂Subordinator.pathJumpMeasure (fun u => X u ω) := by
      calc
        _ = ∫⁻ z, q (proj z) ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω) := by
          rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
          apply lintegral_congr_ae
          filter_upwards [] with z
          simp [q, proj, Set.indicator_apply]
        _ = ∫⁻ z, q z ∂(taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).map proj := by
          symm
          exact lintegral_map hq (by fun_prop)
        _ = ∫⁻ z, q z ∂Subordinator.pathJumpMeasure (fun u => X u ω) := by rw [hmap]
        _ = ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 < t},
            ENNReal.ofReal (z.2 : ℝ)
              ∂Subordinator.pathJumpMeasure (fun u => X u ω) := by
          rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
          apply lintegral_congr_ae
          filter_upwards [] with z
          simp [q, Set.indicator_apply]
    rw [hmass, hs t ht0, ENNReal.toReal_ofReal]
    have hnonneg : 0 ≤ Function.leftLim (fun u => X u ω) t := by
      rw [← hpath.1]
      exact hpath.2.1.le_leftLim ht0
    simpa [X] using hnonneg
  · have htzero : t = 0 := le_antisymm (le_of_not_gt ht0) bot_le
    subst t
    have hleft : Function.leftLim (fun u => X u ω) 0 = 0 := by
      simp [Function.leftLim, hpath.1]
    rw [hleft]
    simp

/-- **Compensation formula** for the jumps of `ξ` (Kyprianou 2014, Thm 4.4, the form used at
L1097–1112): `E Σ_s g(ξ_{s-}, Δξ_s) = E ∫₀^∞ ∫ g(ξ_b, x) Λ(dx) db` for measurable `g ≥ 0`.
NODES `eq:two_point_compensation_integrals`, `eq:two_point_jump_sum`. SOURCE L1091–1117.
CONSUMER `eq:two_point_compensation_integrals` L1097–1117. SIZE M. -/
theorem taggedXi_compensation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ z, g (Function.leftLim (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) z.1,
        (z.2.1 : ℝ)) ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω) ∂P =
      ∫⁻ ω, ∫⁻ b, ∫⁻ x, g ((taggedLampertiXi (e ω) (U ω) b).toReal, (x : ℝ))
        ∂levyMeasureTagged ∂lebesgueNNReal ∂P := by
  have _hp0_used := hp0
  have _hp1_used := hp1
  let X : ℝ≥0 → Ω → ℝ := fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal
  have hX : IsSubordinatorLM X P levyMeasureTagged := by
    exact taggedLampertiXi_isSubordinatorLM P e U he_meas he hU
      (hU_ind.comp measurable_fst measurable_id)
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  change IsLaplacePRM (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P
    (lebesgueNNRealM.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))) at hN
  have hNm := taggedMarkedJumpMeasure_aemeasurable P p e s U he_meas he hs hU
  let G : (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) ×
      Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) → ℝ≥0∞ := fun q =>
    g ((∫⁻ w, ENNReal.ofReal (w.2.1 : ℝ) ∂q.2).toReal, (q.1.2.1 : ℝ))
  have hG : Measurable G := measurable_pastSize_compensatorIntegrand g hg
  have hcomp := LISPowerLaw.Proofs.PoissonTime.IsLaplacePRM.lintegral_predictable
    hN hNm G hG
  have hpast := ae_taggedStrictPast_eq_leftLim P p e s U he_meas he hU hU_ind
  have hleft :
      ∫⁻ ω, ∫⁻ z, G (z, (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).restrict
        {w | w.1 < z.1}) ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω) ∂P =
      ∫⁻ ω, ∫⁻ z, g (Function.leftLim (fun u =>
        (taggedLampertiXi (e ω) (U ω) u).toReal) z.1, (z.2.1 : ℝ))
        ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hpast] with ω hω
    apply lintegral_congr_ae
    filter_upwards [] with z
    simp only [G]
    have hm := hω z.1
    simpa [Function.comp_def] using congrArg (fun x : ℝ => g (x, (z.2.1 : ℝ))) hm
  have hright :
      ∫⁻ ω, ∫⁻ z, G (z, (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).restrict
        {w | w.1 < z.1}) ∂(lebesgueNNRealM.prod
          (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))) ∂P =
      ∫⁻ ω, ∫⁻ b, ∫⁻ x, g ((taggedLampertiXi (e ω) (U ω) b).toReal, (x : ℝ))
        ∂levyMeasureTagged ∂lebesgueNNReal ∂P := by
    have hprod (ω : Ω) :
        Measurable (fun z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) =>
          G (z, (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).restrict
            {w | w.1 < z.1})) := by
      exact hG.comp (measurable_id.prodMk
        (LISPowerLaw.Proofs.PoissonTime.measurable_restrict_strictPast.comp
          (measurable_id.prodMk measurable_const)))
    calc
      _ = ∫⁻ ω, ∫⁻ b, ∫⁻ y,
          G ((b, y), (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).restrict
            {w | w.1 < b}) ∂(levyMeasureTagged.prod
              (bernoulliMeasure Sign.plus Sign.minus p)) ∂lebesgueNNRealM ∂P := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        exact lintegral_prod _ (hprod ω).aemeasurable
      _ = ∫⁻ ω, ∫⁻ b, ∫⁻ y,
          g (Function.leftLim (fun u => X u ω) b, (y.1 : ℝ))
            ∂(levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))
            ∂lebesgueNNRealM ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hpast] with ω hω
        apply lintegral_congr_ae
        filter_upwards [] with b
        apply lintegral_congr_ae
        filter_upwards [] with y
        simp only [G]
        have hm := hω b
        simpa [X] using congrArg (fun x : ℝ => g (x, (y.1 : ℝ))) hm
      _ = ∫⁻ ω, ∫⁻ b, ∫⁻ y,
          g (X b ω, (y.1 : ℝ))
            ∂(levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))
            ∂lebesgueNNRealM ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hX.2.1] with ω hpath
        have hcont := monotone_leftLim_eq_ae_lebesgueNNRealM
          (fun b => X b ω) hpath.2.1
        apply lintegral_congr_ae
        filter_upwards [hcont] with b hb
        apply lintegral_congr_ae
        filter_upwards [] with y
        rw [hb]
      _ = ∫⁻ ω, ∫⁻ b, ∫⁻ x, g (X b ω, (x : ℝ))
            ∂levyMeasureTagged ∂lebesgueNNRealM ∂P := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        apply lintegral_congr_ae
        filter_upwards [] with b
        let F : Set.Ioi (0 : ℝ) × Sign → ℝ≥0∞ := fun y => g (X b ω, (y.1 : ℝ))
        have hF : Measurable F := by
          dsimp [F]
          fun_prop
        change ∫⁻ y, F y ∂levyMeasureTagged.prod
          (bernoulliMeasure Sign.plus Sign.minus p) = ∫⁻ x, g (X b ω, (x : ℝ)) ∂levyMeasureTagged
        rw [lintegral_prod _ hF.aemeasurable]
        apply lintegral_congr_ae
        filter_upwards [] with x
        simp [F, lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ]
  exact hleft.symm.trans (hcomp.trans hright)

end LISPowerLaw.Proofs.TaggedJumps

end
