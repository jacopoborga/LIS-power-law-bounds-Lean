module
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyLaw
public import LISPowerLaw.Proofs.TaggedLaw.AssemblySII
public import LISPowerLaw.Frozen.D91_IsSubordinatorWithLevyMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The tagged Lamperti process satisfies the frozen zero-drift, unkilled subordinator
definition with the tagged Lévy measure. -/
theorem taggedLampertiXi_isSubordinatorWithLevyMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    IsSubordinatorWithLevyMeasure
      (fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal) P levyMeasureTagged := by
  have hpath := ae_taggedLampertiXi_real_path_properties P e U he_meas he hU hU_ind
  have hstat := taggedKilledProcess_hasStatIndepIncrements P e U he_meas he hU hU_ind
  refine ⟨inferInstance, hpath, hstat.1, hstat.2, ?_⟩
  intro t q hq
  obtain ⟨Ω', mΩ', P', η, hηm, hη⟩ := exists_taggedLevySubordinator
  let U₀ := hU.aemeasurable.mk U
  let X : Ω → ℝ := fun ω => (taggedLampertiXi (e ω) (U ω) t).toReal
  let F : Ω → ℝ := fun ω => Real.exp (-q * X ω)
  have hXiENNmeas : Measurable (fun ω =>
      (taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) := by
    exact measurable_taggedLampertiXi_toENNReal e U₀
      he_meas hU.aemeasurable.measurable_mk t
  have hXENNtoRealMeas : Measurable (fun ω =>
      ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal).toReal) :=
    ENNReal.measurable_toReal.comp hXiENNmeas
  have hAEX : AEMeasurable X P := by
    apply hXENNtoRealMeas.aemeasurable.congr
    filter_upwards [ae_isLampertiPath_taggedFragmentLength P e U he_meas he hU,
      ae_taggedLampertiXi_finite_at P e U he_meas he hU hU_ind t,
      hU.aemeasurable.ae_eq_mk] with ω hF hfinite hu
    change ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal).toReal =
      (taggedLampertiXi (e ω) (U ω) t).toReal
    rw [hu]
    have hxi : taggedLampertiXi (e ω) (U ω) =
        Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U ω) r) := rfl
    have hnonneg : 0 ≤ (taggedLampertiXi (e ω) (U ω) t).toReal := by
      rw [hxi]
      exact EReal.toReal_nonneg (Lamperti.xiOf_nonneg hF t)
    have hfinite' : taggedLampertiXi (e ω) (U₀ ω) t ≠ ⊤ := by
      simpa [U₀, hu] using hfinite
    have hnonneg' : 0 ≤ (taggedLampertiXi (e ω) (U₀ ω) t).toReal := by
      simpa [U₀, hu] using hnonneg
    dsimp [U₀]
    rw [EReal.toENNReal_of_ne_top hfinite']
    rw [ENNReal.toReal_ofReal hnonneg']
  have hFmeas : AEMeasurable F P := by
    dsimp [F]
    exact (Real.measurable_exp.comp_aemeasurable
      ((measurable_const_mul (-q)).comp_aemeasurable hAEX))
  have hInt : Integrable F P := by
    refine (integrable_const (1 : ℝ)).mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [hpath] with ω hω
    have hXnonneg : 0 ≤ X ω := by
      have h := hω.2.1 (bot_le : (0 : ℝ≥0) ≤ t)
      change (taggedLampertiXi (e ω) (U ω) 0).toReal ≤ X ω at h
      rw [hω.1] at h
      exact h
    have hFnonneg : 0 ≤ F ω := Real.exp_nonneg _
    have hFle : F ω ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_nonneg hq hXnonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg hFnonneg]
    exact hFle
  have hηLap := hη.2.2.2.2 t q hq
  have hLapEq := @taggedKilledProcess_laplace_eq_subordinator
    Ω _ P inferInstance e U he_meas he hU hU_ind Ω' mΩ' P' hη.1 η hη hηm t q hq
  refine ⟨hInt, hηLap.2.1, ?_⟩
  calc
    ∫ ω, F ω ∂P = ∫ ω, Real.exp (-q * η t ω) ∂P' := by
      calc
        ∫ ω, F ω ∂P = ∫ ω, Real.exp (-q *
            (taggedLampertiXi (e ω) (U₀ ω) t).toReal) ∂P := by
          apply integral_congr_ae
          filter_upwards [hU.aemeasurable.ae_eq_mk] with ω hu
          dsimp [F, X]
          rw [hu]
        _ = ∫ ω, Real.exp (-q * η t ω) ∂P' := hLapEq
    _ = Real.exp (-(t : ℝ) *
        ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂levyMeasureTagged) := hηLap.2.2

end LISPowerLaw.Proofs.TaggedLaw

end
