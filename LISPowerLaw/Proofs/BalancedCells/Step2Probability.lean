module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.Step3UnionInclusion
public import LISPowerLaw.Proofs.BalancedCells.SelectedMinima
public import LISPowerLaw.Proofs.CellMeasurability.NotDiscarded
public import LISPowerLaw.Proofs.CellMeasurability.BalancedHeight
public import LISPowerLaw.Proofs.GateStatements.W3
public import LISPowerLaw.Proofs.LawTransfer.LISChoice

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

universe u

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem prop_first_step2_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1})
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (_hm : 0 < m)
    (h132 : LISPowerLaw.Proofs.GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} ≤
      ENNReal.ofReal ((r : ℝ) ^ m) := by
  classical
  let _ := p
  let _ := hp0
  let _ := hp1
  let _ := hs
  let _ := hes
  let raw : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  let state : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let pairRaw : Ω × I → ((I → ℝ) × (ℕ → Sign)) × I := Prod.map raw id
  have hNDmeas := LISPowerLaw.Proofs.CellMeasurability.measurableSet_notDiscardedUpTo
    e s η hη_meas r m
  have hNDcomap : MeasurableSet[MeasurableSpace.comap pairRaw inferInstance]
      {q : Ω × I | NotDiscardedUpTo (e q.1) (s q.1) (η q.1) r q.2 m} := by
    let mRaw : MeasurableSpace ((I → ℝ) × (ℕ → Sign)) := inferInstance
    let mI : MeasurableSpace I := inferInstance
    have heq : MeasurableSpace.comap pairRaw (mRaw.prod mI) =
        (mRaw.comap raw).prod mI := by
      simpa [pairRaw] using
        (MeasurableSpace.comap_prodMap raw (id : I → I))
    change MeasurableSet[(MeasurableSpace.comap pairRaw (mRaw.prod mI))]
      {q : Ω × I | NotDiscardedUpTo (e q.1) (s q.1) (η q.1) r q.2 m}
    rw [heq]
    exact hNDmeas
  obtain ⟨B, hB, hBpre⟩ := MeasurableSpace.measurableSet_comap.mp hNDcomap
  let rawOfState : C(I, ℝ) × (ℕ → Sign) → (I → ℝ) × (ℕ → Sign) :=
    fun z => ((fun t => z.1 t), z.2)
  have hpath : Measurable (fun f : C(I, ℝ) => fun t : I => f t) :=
    measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  have hrawOfState : Measurable rawOfState := hpath.comp measurable_fst |>.prodMk measurable_snd
  let rawStateTag : (C(I, ℝ) × (ℕ → Sign)) × I → ((I → ℝ) × (ℕ → Sign)) × I :=
    fun q => (rawOfState q.1, q.2)
  have hrawStateTag : Measurable rawStateTag := by
    change Measurable (fun q : (C(I, ℝ) × (ℕ → Sign)) × I => (rawOfState q.1, q.2))
    exact (hrawOfState.comp measurable_fst).prodMk measurable_snd
  let ndBase : Set ((C(I, ℝ) × (ℕ → Sign)) × I) := rawStateTag ⁻¹' B
  have hndBase : MeasurableSet ndBase := hB.preimage hrawStateTag
  let nthValue : ((C(I, ℝ) × (ℕ → Sign)) × I) → EReal := fun q =>
    nthBalancedNegHeight q.1.1 q.1.2 r q.2 m
  let nthArg : ((C(I, ℝ) × (ℕ → Sign)) × I) →
      C(I, ℝ) × (ℕ → Sign) × I := fun q => (q.1.1, q.1.2, q.2)
  have hnthArg : Measurable nthArg := by fun_prop
  have hnth : Measurable nthValue := by
    change Measurable ((fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      nthBalancedNegHeight z.1 z.2.1 r z.2.2 m) ∘ nthArg)
    exact (LISPowerLaw.Proofs.CellMeasurability.measurable_nthBalancedNegHeight r m).comp hnthArg
  let finiteHeight : Set ((C(I, ℝ) × (ℕ → Sign)) × I) := {q | nthValue q < ⊤}
  have hfiniteHeight : MeasurableSet finiteHeight := measurableSet_lt hnth measurable_const
  let A : Set ((C(I, ℝ) × (ℕ → Sign)) × I) := ndBase ∩ finiteHeight
  have hA : MeasurableSet A := hndBase.inter hfiniteHeight
  let stateAEM : Ω → C(I, ℝ) × (ℕ → Sign) := state
  have hstateAEM : AEMeasurable stateAEM P := by
    have he : Measurable e := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he_meas
    exact he.aemeasurable.prodMk hs.aemeasurable
  let V : ℕ → Ω → I := fun _ ω => U ω
  have hconst : Measurable (fun x : I => fun _ : ℕ => x) :=
    measurable_pi_iff.2 fun _ => measurable_id
  have hUIndRaw : IndepFun raw U P := hU_ind
  have hVIndRaw : IndepFun raw (fun ω i => V i ω) P := hUIndRaw.comp measurable_id hconst
  have hVInd := LISPowerLaw.Proofs.LawTransfer.indepFun_continuousState_of_raw e s V hVIndRaw
  have hInd : IndepFun stateAEM U P := by
    have h := hVInd.comp measurable_id (measurable_pi_apply 0)
    change IndepFun stateAEM U P at h
    exact h
  have hFiniteTag := h132 p hp0 hp1 P e s U he_meas he hs hes hU hU_ind r m
  have hSectionEq (ω : Ω) :
      {t : I | (stateAEM ω, t) ∈ A} =
        {t : I | NotDiscardedUpTo (e ω) (s ω) (η ω) r t m ∧
          nthBalancedNegHeight (e ω) (s ω) r t m < ⊤} := by
    ext t
    constructor
    · intro ht
      have hND : NotDiscardedUpTo (e ω) (s ω) (η ω) r t m := by
        have hpre := congrArg (fun S => (ω, t) ∈ S) hBpre
        simpa [ndBase, rawStateTag, rawOfState, raw, pairRaw, state, stateAEM] using hpre.mp ht.1
      have hnth : nthBalancedNegHeight (e ω) (s ω) r t m < ⊤ := by
        exact ht.2
      exact ⟨hND, hnth⟩
    · rintro ⟨hND, hnth⟩
      constructor
      · have hpre := congrArg (fun S => (ω, t) ∈ S) hBpre
        have hmem : (raw ω, t) ∈ B := by simpa [raw, pairRaw] using hpre.mpr hND
        simpa [ndBase, rawStateTag, rawOfState, raw, pairRaw, state, stateAEM] using hmem
      · exact hnth
  have hBound :
      ∫⁻ ω, volume {t : I | (stateAEM ω, t) ∈ A} ∂P ≤ ENNReal.ofReal ((r : ℝ) ^ m) := by
    have hprops := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
    calc
      ∫⁻ ω, volume {t : I | (stateAEM ω, t) ∈ A} ∂P =
          ∫⁻ ω, volume {t : I | NotDiscardedUpTo (e ω) (s ω) (η ω) r t m ∧
            nthBalancedNegHeight (e ω) (s ω) r t m < ⊤} ∂P := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        rw [hSectionEq ω]
      _ ≤ ENNReal.ofReal ((r : ℝ) ^ m) := by
        calc
          ∫⁻ ω, volume {t : I | NotDiscardedUpTo (e ω) (s ω) (η ω) r t m ∧
              nthBalancedNegHeight (e ω) (s ω) r t m < ⊤} ∂P ≤
            ∫⁻ ω, ENNReal.ofReal ((r : ℝ) ^ m) ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [hprops] with ω hω
              exact volume_notDiscardedUpTo_le (e ω) (s ω) (η ω) (hη ω) hω r m
          _ = ENNReal.ofReal ((r : ℝ) ^ m) := by simp
  have hFubini :
      P {ω | (stateAEM ω, U ω) ∈ A} =
        ∫⁻ ω, volume {t : I | (stateAEM ω, t) ∈ A} ∂P := by
    exact (lintegral_sections_eq_prob_event_of_indep_uniform P stateAEM U
      hstateAEM hU hInd A hA).symm
  have hEventEq :
      {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} =ᵐ[P]
        {ω | (stateAEM ω, U ω) ∈ A} := by
    filter_upwards [hFiniteTag] with ω hfin
    constructor
    · intro hND
      constructor
      · have hpre := congrArg (fun S => (ω, U ω) ∈ S) hBpre
        have hmem : (raw ω, U ω) ∈ B := by simpa [raw, pairRaw] using hpre.mpr hND
        simpa [ndBase, rawStateTag, rawOfState, raw, pairRaw, state, stateAEM] using hmem
      · exact hfin
    · intro hAω
      have hpre := congrArg (fun S => (ω, U ω) ∈ S) hBpre
      have hND : NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m := by
        exact hpre.mp (by simpa [ndBase, rawStateTag, rawOfState, raw, pairRaw, state, stateAEM] using hAω.1)
      exact hND
  calc
    P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} =
        P {ω | (stateAEM ω, U ω) ∈ A} := measure_congr hEventEq
    _ = ∫⁻ ω, volume {t : I | (stateAEM ω, t) ∈ A} ∂P := hFubini
    _ ≤ ENNReal.ofReal ((r : ℝ) ^ m) := hBound

end LISPowerLaw.Proofs.BalancedCells

end
