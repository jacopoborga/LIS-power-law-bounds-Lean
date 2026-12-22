module

public import LISPowerLaw.Proofs.Paper.PSSMP.Markov

/-! Use the same excursion and tag law at every initial mass. Transfer the initial
value and each ordered pair of coordinates from the original sample space. Combine
these facts with the measurable kernel, branching identity and scaling law, then
identify the whole path at mass one. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.PSSMP

open LISPowerLaw
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 2.3, L770–777. The tagged length path has the law started at one. -/
theorem prop2_3_self_similar_markov
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∃ Q : ℝ≥0 → Measure (ℝ≥0 → ℝ≥0),
      IsAbsorbedPositiveSelfSimilarMarkov Q (-(1 / 2 : ℝ)) ∧
      HasLaw (fun ω (h : ℝ≥0) => (taggedFragmentLength (e ω) (U ω) h).toNNReal) (Q 1) P :=
by
  have hZ : AEMeasurable (sample e U) P :=
    TagBranching.aemeasurable_rawPathTag_of_uniformTag e U he_meas hU
  have hμ : IsProbabilityMeasure (P.map (sample e U)) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hpath := TaggedLaw.ae_isLampertiPath_taggedFragmentLength P e U he_meas he hU
  have hW (x : ℝ≥0) : AEMeasurable (fun ω => scaled x (sample e U ω)) P :=
    (measurable_scaled_start x).comp_aemeasurable hZ
  refine ⟨laws (P.map (sample e U)), ?_, ?_⟩
  · refine ⟨laws_probability _, ?_, ?_, measurable_laws _,
      markov_laws P e U he_meas he hU hU_ind, fun x _ r _ => laws_scale _ x r⟩
    · intro x
      rw [laws_sample hZ x]
      have hmeas : MeasurableSet {w : ℝ≥0 → ℝ≥0 | w 0 = x} :=
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const
      exact (ae_map_iff (hW x) hmeas).mpr (hpath.mono fun _ hf => scaled_zero_time x hf)
    · intro x s t hst
      rw [laws_sample hZ x]
      have hmeas : MeasurableSet {w : ℝ≥0 → ℝ≥0 | w t ≤ w s} :=
        measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
      have hle : ∀ᵐ w ∂P.map (fun ω => scaled x (sample e U ω)), w t ≤ w s :=
        (ae_map_iff (hW x) hmeas).mpr (hpath.mono fun _ hf => scaled_antitone x hf hst)
      filter_upwards [hle] with w hw hz
      exact le_antisymm (hw.trans_eq hz) zero_le
  · have heq : (fun ω (h : ℝ≥0) => (taggedFragmentLength (e ω) (U ω) h).toNNReal) =
        fun ω => scaled 1 (sample e U ω) := by
      funext ω h
      simp [sample, scaled_apply, height]
    rw [heq, laws_sample hZ 1]
    exact hasLaw_map (hW 1)

end LISPowerLaw.Proofs.Paper.PSSMP

end
