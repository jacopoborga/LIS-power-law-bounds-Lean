module

public import LISPowerLaw.Proofs.Paper.Asymptotics.SplitComparison
public import LISPowerLaw.Proofs.Paper.Asymptotics.FirstMoment

/-!
Condition on the continuous excursion and its signs. The single and double
survival probabilities are the first and second moments of surviving volume.
This gives both transfer across spaces and a positive lower bound via variance.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching
open scoped unitInterval ENNReal NNReal

abbrev SignedExcursion := C(I, ℝ) × (ℕ → Sign)

def survivalSet (ε : Set.Ioi (0 : ℝ)) : Set (SignedExcursion × I) :=
  {z | survives z.1.1 z.1.2 z.2 ε}

theorem survivalSet_measurable (ε : Set.Ioi (0 : ℝ)) : MeasurableSet (survivalSet ε) := by
  obtain ⟨A, hA, ht⟩ := Gates.W2.survival_measurableSet ε
  let X := fun z : SignedExcursion × I => ((fun t => z.1.1 t), z.1.2, z.2)
  have hX : Measurable X :=
    (measurable_pi_iff.mpr fun t =>
      (continuous_eval_const t).measurable.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd)
  have heq : survivalSet ε = X ⁻¹' A := Set.ext fun z => (ht z.1.1 z.1.2 z.2).symm
  rw [heq]
  exact hA.preimage hX

noncomputable def survivingVolume (ε : Set.Ioi (0 : ℝ)) (z : SignedExcursion) : ℝ :=
  (volume (Prod.mk z ⁻¹' survivalSet ε)).toReal

theorem pair_volume {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (hs : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) :
    (pairProb P e s U V ε).toReal =
      ∫ z, survivingVolume ε z ^ 2 ∂P.map (fun ω => (e ω, s ω)) := by
  let B : Set (SignedExcursion × I × I) := {z | (z.1, z.2.1) ∈ survivalSet ε ∧
    (z.1, z.2.2) ∈ survivalSet ε}
  have hm := survivalSet_measurable ε
  have hB : MeasurableSet B :=
    (hm.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
      (hm.preimage (measurable_fst.prodMk measurable_snd.snd))
  let μ := P.map fun ω => (e ω, s ω)
  let ν := (volume : Measure I).prod (volume : Measure I)
  have hp : pairProb P e s U V ε = μ.prod ν B :=
    (twoTag_continuous_state_pair_hasLaw_prod P e s U V he_meas hs hU hV hUV hUVind).measure_eq hB
  rw [hp, Measure.prod_apply hB, ← integral_toReal
    (measurable_measure_prodMk_left hB).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with z
  change ((volume.prod volume) ((Prod.mk z ⁻¹' survivalSet ε) ×ˢ
    (Prod.mk z ⁻¹' survivalSet ε))).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, sq]
  rfl

theorem pair_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (hs : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) :
    (P {ω | survives (e ω) (s ω) (U ω) ε}).toReal ^ 2 ≤ (pairProb P e s U V ε).toReal := by
  let μ := P.map fun ω => (e ω, s ω)
  have hX := (ContinuousMap.measurable_iff_eval.mpr he_meas).aemeasurable.prodMk hs
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hm := survivalSet_measurable ε
  have htag := (indep_continuous_state (twoTag_indep_state hUVind).1).hasLaw_prod
    (hasLaw_map hX) hU
  have hp : P {ω | survives (e ω) (s ω) (U ω) ε} = μ.prod volume (survivalSet ε) :=
    htag.measure_eq hm
  have hVmeas : Measurable (survivingVolume ε) :=
    (measurable_measure_prodMk_left hm).ennreal_toReal
  have hL : MemLp (survivingVolume ε) 2 μ := by
    refine MemLp.of_bound hVmeas.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    unfold survivingVolume
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hv := variance_nonneg (survivingVolume ε) μ
  rw [variance_eq_sub hL] at hv
  rw [pair_volume P e s U V he_meas hs hU hV hUV hUVind ε, hp, Measure.prod_apply hm,
    ← integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  exact sub_nonneg.mp hv

end LISPowerLaw.Proofs.Paper.Asymptotics

end
