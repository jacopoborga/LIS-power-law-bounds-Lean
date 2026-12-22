module

public import LISPowerLaw.Proofs.KillingEstimates.FirstMomentEstimateBase
public import LISPowerLaw.Proofs.KillingEstimates.PassageEvaluationMeasurable

/-! Killing clock, passage survival, and first-moment estimate bounds. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

/-- T122's exponential tail makes the tagged first killing time finite almost surely. -/
theorem ae_taggedKillingTime_ne_top_of_T122
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    P {ω | markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} = ⊤} = 0 := by
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hrate : 0 < 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi) := by positivity
  exact measure_eq_zero_killingTime_eq_top_of_exp_tail P
    (fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
    (2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) hrate h122out.2.1

/-- T122 independence of the selected path and killing time transfers to first passage;
T121 supplies the path monotonicity. -/
theorem indepFun_taggedKillingTime_selectedPassage_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (x : ℝ) (h121 : GateStatements.taggedXi_selected_killing.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    IndepFun
      (fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
      (fun ω => firstPassageTime (fun t =>
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} t).toReal) x) P := by
  have h121out := h121 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hmono : ∀ᵐ ω ∂P, Monotone (fun t =>
      (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} t).toReal) := by
    have hsub := h121out.1
    filter_upwards [hsub.2.1] with ω hω
    exact hω.2.1
  exact indepFun_firstPassageTime_of_monotone
    (fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
    (fun t ω => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} t).toReal)
    x h122out.2.2 hmono

/-- The selected passage survives the independent killing clock with probability bounded
by the T127 exponential upper moment. -/
theorem tagged_survival_probability_upper_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ))
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h121 : GateStatements.taggedXi_selected_killing.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u})
    (h127 : GateStatements.lem2_5_asymptotics_subordinator.{u}) :
    P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)} ≤
        ENNReal.ofReal ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) := by
  let η : ℝ≥0 → Ω → ℝ := fun u ω =>
    (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
  let ν : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected ⟨p, hp0, hp1⟩
  let rate : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let rateLower : ℝ := lambdaLower ⟨p, hp0, hp1⟩
  have h121out := h121 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hSub : IsSubordinatorWithLevyMeasure η P ν := by
    simpa [η, ν] using h121out.1
  have hMom := selected_passage_moment_bounds_of_gates P p hp0 hp1 e s U
    he_meas he hs hes hU hUind h121 h127
  have hPassMeas (x : ℝ) : AEMeasurable
      (fun ω => firstPassageTime (fun u => η u ω) x) P :=
    aemeasurable_firstPassageTime_of_subordinator P η ν x hSub
  have hPassFinite (x : ℝ) (hx : 0 < x) :
      P {ω | firstPassageTime (fun u => η u ω) x = ⊤} = 0 := by
    have hfinite := ae_firstPassage_ne_top_of_exp_moment_upper P
      (fun x ω => firstPassageTime (fun u => η u ω) x) rate rateLower
      (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1 hPassMeas
      (fun x y hxy ω => firstPassageTime_mono_level (fun u => η u ω) hxy)
      (by
        intro x hx
        simpa [η, rate, rateLower] using hMom.2 0 (by
          exact neg_lt_zero.mpr (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1) x hx)
    simpa using hfinite x hx
  have hKill : AEMeasurable (fun ω => markedFirstTime
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) P := by
    exact aemeasurable_markedFirstTime_of_counts P
      (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} (by
        intro t
        have hY : MeasurableSet {y : Set.Ioi (0 : ℝ) | Real.log 2 < (y : ℝ)} :=
          measurableSet_lt measurable_const measurable_subtypeVal
        have hC : MeasurableSet {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ t ∧ Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} := by
          change MeasurableSet (Set.Iic t ×ˢ
            ({y : Set.Ioi (0 : ℝ) | Real.log 2 < (y : ℝ)} ×ˢ {Sign.minus}))
          exact measurableSet_Iic.prod (hY.prod (measurableSet_singleton Sign.minus))
        have hPRM := h120 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
        have hcount := aemeasurable_count_of_poissonRandomMeasure P
          (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          (lebesgueNNReal.prod (levyMeasureTagged.prod
            (bernoulliMeasure Sign.plus Sign.minus p))) hPRM.2 _ hC
          (taggedKilledSlab_intensity_lt_top p t).ne
        simpa using hcount)
  have hKillFinite : ∀ᵐ ω ∂P, markedFirstTime
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} ≠ ⊤ := by
    have htop := ae_taggedKillingTime_ne_top_of_T122 P p hp0 hp1 e s U
      he_meas he hs hes hU hUind h122
    rw [ae_iff]
    simpa [ne_eq] using htop
  have hInd (x : ℝ) : IndepFun
      (fun ω => firstPassageTime (fun u => η u ω) x)
      (fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) P := by
    have h := indepFun_taggedKillingTime_selectedPassage_of_gates P p hp0 hp1
      e s U he_meas he hs hes hU hUind x h121 h122
    simpa [η] using h.symm
  have hpassBound (x : ℝ) (hx : 0 < x) :
      P {ω | firstPassageTime (fun u => η u ω) x <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} ≤
        ENNReal.ofReal (Real.exp (-rateLower * x)) := by
    let X : Ω → ℝ≥0∞ := fun ω => firstPassageTime (fun u => η u ω) x
    let K : Ω → ℝ≥0∞ := fun ω => markedFirstTime
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
    have hXfinite : ∀ᵐ ω ∂P, X ω ≠ ⊤ := by
      have htop := hPassFinite x hx
      rw [ae_iff]
      simpa [X, ne_eq] using htop
    have htail (t : ℝ≥0) : P {ω | (t : ℝ≥0∞) < K ω} =
        ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := by
      simpa [K, rate] using h122out.2.1 t
    have hfac := measure_lt_eq_lintegral_exp_of_indep_ennreal P X K rate
      (hPassMeas x) hKill (hInd x) hXfinite hKillFinite htail
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (X ω).toReal)) ∂P := hfac
      _ ≤ ENNReal.ofReal (Real.exp (-rateLower * x)) := by
        simpa [X, η, rate, rateLower] using hMom.2 0
          (neg_lt_zero.mpr (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1) x hx
  by_cases hε : (ε : ℝ) < 1
  · have hx : 0 < -Real.log (ε : ℝ) := by
      have hlog : Real.log (ε : ℝ) < 0 := by
        calc Real.log (ε : ℝ) < Real.log 1 := Real.log_lt_log ε.2 hε
          _ = 0 := Real.log_one
      linarith
    have hTransfer := ae_taggedSurvival_implies_selectedPassage_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122
    have hmeasure : P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} ≤
        P {ω | firstPassageTime (fun u => η u ω) (-Real.log (ε : ℝ)) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} := by
      exact measure_mono_ae hTransfer
    calc
      _ ≤ P {ω | firstPassageTime (fun u => η u ω) (-Real.log (ε : ℝ)) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} := hmeasure
      _ ≤ ENNReal.ofReal (Real.exp (-rateLower * (-Real.log (ε : ℝ)))) :=
        hpassBound (-Real.log (ε : ℝ)) hx
      _ = ENNReal.ofReal ((ε : ℝ) ^ rateLower) := by
        congr 1
        exact exp_neg_mul_neg_log_eq_rpow ε.property
  · have hpow : 1 ≤ (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩ :=
      Real.one_le_rpow (le_of_not_gt hε)
        (le_of_lt (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1)
    calc
      _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) :=
        ENNReal.ofReal_le_ofReal hpow

/-- On survival, the fragment power dominates the selected Lamperti process's
exponential at its first passage, before the killing jump. -/
theorem ae_tagged_survival_fragment_power_ge_selected_firstPassage_exponential_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) →
      Real.exp (-ζ * (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
        (firstPassageTime (fun u =>
          (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
          (-Real.log ε)).toNNReal).toReal) ≤
        taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) ^ ζ := by
  have hEU : IndepFun (fun ω t => e ω t) U P := by
    convert (hUind.comp measurable_id measurable_fst).symm using 1 <;>
      funext ω <;> rfl
  have h119out := h119 P e U he_meas he hU hEU
  have hreg : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) :=
    ae_regular_uniform_tag_of_process_independence P e s U he_meas he hU hUind
  have hpos : ∀ᵐ ω ∂P, 0 < e ω (U ω) := by
    filter_upwards [h119out.1] with ω hfinite
    exact positive_tag_of_taggedLampertiXi_finite (e ω) (U ω) hfinite
  have hHitEnd : ∀ᵐ ω ∂P, taggedHittingTime (e ω) (U ω) ε < e ω (U ω) := by
    filter_upwards [hreg, hpos] with ω hreg hpos
    exact_mod_cast taggedHittingTime_lt_endpoint_of_regular (e ω) (U ω) hreg hpos ε
  have hXiMono : ∀ᵐ ω ∂P, Monotone (fun u =>
      (taggedLampertiXi (e ω) (U ω) u).toReal) := by
    have hsub := h119out.2.1
    filter_upwards [hsub.2.1] with ω hω
    exact hω.2.1
  have hFragment : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      taggedFragmentLength (e ω) (U ω) h = Real.exp (-(taggedLampertiXi (e ω) (U ω)
        (lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩).toNNReal).toReal) := by
    filter_upwards [h119out.2.2] with ω hω
    exact fun h hh hhEnd => (hω h hh hhEnd).2
  have hTagPass := ae_taggedSurvival_implies_taggedXi_passage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h122
  have hEqBefore := ae_taggedXi_eq_selected_before_killing_of_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hUind h120
  have hTimeEq := ae_tagged_survival_selected_passage_time_eq_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122
  filter_upwards [hHitEnd, hXiMono, hFragment, hTagPass, hEqBefore, hTimeEq]
    with ω hHitEnd hXiMono hFragment hTagPass hEqBefore hTimeEq
  intro hSurvive
  have hTpass := hTagPass hSurvive
  have hTfinite : firstPassageTime (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
      (-Real.log ε) ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hTpass le_top)
  have hTselected := hTimeEq hSurvive
  have hEqAtT :
      (taggedLampertiXi (e ω) (U ω)
        (firstPassageTime (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          (-Real.log ε)).toNNReal).toReal =
      (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
        (firstPassageTime (fun u =>
          (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
          (-Real.log ε)).toNNReal).toReal := by
    have hbefore : (firstPassageTime (fun u =>
        (taggedLampertiXi (e ω) (U ω) u).toReal) (-Real.log ε)).toNNReal <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
      rw [ENNReal.coe_toNNReal hTfinite]
      exact hTpass
    have hsum := hEqBefore (firstPassageTime (fun u =>
      (taggedLampertiXi (e ω) (U ω) u).toReal) (-Real.log ε)).toNNReal hbefore
    rw [hTselected] at hsum ⊢
    exact hsum
  have hpoint := tagged_hitting_fragment_power_ge_firstPassage_exponential
    (e ω) (U ω) ε ζ hζ (taggedHittingTime_nonneg (e ω) (U ω) ε)
    hHitEnd (hXiMono) (fun u => taggedLampertiXi_toReal_nonneg (e ω) (U ω) u)
    hFragment (hTfinite)
  rw [← hEqAtT]
  exact hpoint

/-- T127's upper passage estimate and the pointwise fragment bound give the upper
first-moment power bound. -/
theorem tagged_first_moment_upper_bound_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ))
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h121 : GateStatements.taggedXi_selected_killing.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u})
    (h127 : GateStatements.lem2_5_asymptotics_subordinator.{u}) :
    (∫ ω, (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω) then
      taggedFragmentLength (e ω) (U ω)
        (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) ∂P) ≤
      (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩) := by
  let A : Set Ω := {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
    taggedKillingHeight (e ω) (s ω) (U ω)}
  let f : Ω → ℝ := fun ω => if ω ∈ A then
    taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0
  have hHit : AEMeasurable
      (fun ω => (taggedHittingTime (e ω) (U ω) ε : EReal)) P := by
    exact measurable_coe_real_ereal.comp_aemeasurable
      (aemeasurable_taggedHittingTime_of_inputs P e U he_meas hU ε)
  have hKill : AEMeasurable
      (fun ω => taggedKillingHeight (e ω) (s ω) (U ω)) P :=
    aemeasurable_taggedKillingHeight_of_inputs P e s U p he_meas hs hU
  have hA : NullMeasurableSet A P := by
    change NullMeasurableSet
      ((fun ω => ((taggedHittingTime (e ω) (U ω) ε : EReal),
        taggedKillingHeight (e ω) (s ω) (U ω))) ⁻¹' {z : EReal × EReal | z.1 < z.2}) P
    exact (hHit.prodMk hKill).nullMeasurableSet_preimage
      (measurableSet_lt measurable_fst measurable_snd)
  have hEq : f = fun ω => if (taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0 := by
    funext ω
    simp [f, A]
  have hf : Integrable f P := by
    rw [hEq]
    exact tagged_first_moment_integrable_of_aemeasurable P e s U ε ζ hζ _
      (aemeasurable_tagged_first_moment_integrand P e s U p he_meas hs hU ε ζ hζ) rfl
  have hSupport : ∀ ω ∉ A, f ω = 0 := by
    intro ω hω
    change (if ω ∈ A then _ else 0) = 0
    simp [hω]
  have hBound : ∀ ω ∈ A, f ω ≤ (ε : ℝ) ^ ζ := by
    intro ω hω
    have hle := tagged_first_moment_integrand_le_threshold_power
      (e ω) (s ω) (U ω) ε ζ hζ
    simpa [f, A, hω] using hle
  have hprob := tagged_survival_probability_upper_of_gates P p hp0 hp1 e s U
    he_meas he hs hes hU hUind ε h119 h120 h121 h122 h127
  have hprobReal : (P A).toReal ≤ (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩ := by
    calc
      (P A).toReal ≤ (ENNReal.ofReal
          ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      _ = _ := by
        rw [ENNReal.toReal_ofReal]
        exact Real.rpow_nonneg ε.2.le _
  have hBase : 0 ≤ (ε : ℝ) ^ ζ := Real.rpow_nonneg ε.2.le ζ
  calc
    _ = ∫ ω, f ω ∂P := by rw [hEq]
    _ ≤ (ε : ℝ) ^ ζ * (P A).toReal :=
      integral_le_bound_mul_measure_of_support P A hA f _ hf hBound hSupport
    _ ≤ (ε : ℝ) ^ ζ * (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩ :=
      mul_le_mul_of_nonneg_left hprobReal hBase
    _ = (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩) := by
      rw [← Real.rpow_add ε.property]

theorem prop_first_moment_estimate_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h121 : GateStatements.taggedXi_selected_killing.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u})
    (h127 : GateStatements.lem2_5_asymptotics_subordinator.{u}) :
    (∀ ε : Set.Ioi (0 : ℝ), Integrable (fun ω => if (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω) then
      taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) P) ∧
    ∃ c : ℝ, 0 < c ∧ (∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
        c * (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩) ≤
          ∫ ω, (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
          taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) ∂P) ∧
      (-(lambdaLower ⟨p, hp0, hp1⟩) < ζ → ∀ ε : Set.Ioi (0 : ℝ),
        (∫ ω, (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω) then
          taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) ∂P) ≤
          (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) := by
  refine ⟨?_, ?_⟩
  · intro ε
    exact tagged_first_moment_integrable_of_aemeasurable P e s U ε ζ hζ
      (fun ω => if (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0)
      (aemeasurable_tagged_first_moment_integrand P e s U p he_meas hs hU ε ζ hζ)
      rfl
  · have hUpper : -(lambdaLower ⟨p, hp0, hp1⟩) < ζ → ∀ ε : Set.Ioi (0 : ℝ),
        (∫ ω, (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω) then
          taggedFragmentLength (e ω) (U ω)
            (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) ∂P) ≤
          (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩) := by
      intro _ ε
      exact tagged_first_moment_upper_bound_of_gates P p hp0 hp1 e s U
        he_meas he hs hes hU hUind ε ζ hζ h119 h120 h121 h122 h127
    let η : ℝ≥0 → Ω → ℝ := fun u ω =>
      (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
    let ν : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected ⟨p, hp0, hp1⟩
    let rate : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
    let rateLower : ℝ := lambdaLower ⟨p, hp0, hp1⟩
    have hMom := selected_passage_moment_bounds_of_gates P p hp0 hp1 e s U
      he_meas he hs hes hU hUind h121 h127
    have hLower : ∃ c : ℝ, 0 < c ∧ ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
        c * (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩) ≤
          ∫ ω, (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) ∂P := by
      let p' : Set.Ioo (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
      let η : ℝ≥0 → Ω → ℝ := fun u ω =>
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
      let ν : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected p'
      let rate : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
      let rateLower : ℝ := lambdaLower p'
      obtain ⟨cBase, hcBase, hMomentLower⟩ := hMom.1 ζ hζ
      have hRateLower : 0 < rateLower := (lambdaLower_spec p').choose.1
      have hMomUpper (x : ℝ) (hx : 0 < x) :
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate *
            (firstPassageTime (fun u => η u ω) x).toReal -
            ζ * η (firstPassageTime (fun u => η u ω) x).toNNReal ω)) ∂P ≤
            ENNReal.ofReal (Real.exp (-(rateLower + ζ) * x)) := by
        simpa [η, rate, rateLower] using hMom.2 ζ (by linarith) x hx
      have hSub : IsSubordinatorWithLevyMeasure η P ν := by
        have h121out := h121 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
        simpa [η, ν] using h121out.1
      have hPathInd : IndepFun (fun ω => markedFirstTime
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
          (fun ω u => η u ω) P := by
        have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
        simpa [η] using h122out.2.2
      have hXMeas (x : ℝ) : AEMeasurable
          (fun ω => firstPassageTime (fun u => η u ω) x) P :=
        aemeasurable_firstPassageTime_of_subordinator P η ν x hSub
      have hKillMeas : AEMeasurable (fun ω => markedFirstTime
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) P := by
        exact aemeasurable_markedFirstTime_of_counts P
          (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} (by
            intro t
            have hY : MeasurableSet {y : Set.Ioi (0 : ℝ) | Real.log 2 < (y : ℝ)} :=
              measurableSet_lt measurable_const measurable_subtypeVal
            have hC : MeasurableSet {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
                z.1 ≤ t ∧ Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} := by
              change MeasurableSet (Set.Iic t ×ˢ
                ({y : Set.Ioi (0 : ℝ) | Real.log 2 < (y : ℝ)} ×ˢ {Sign.minus}))
              exact measurableSet_Iic.prod (hY.prod (measurableSet_singleton Sign.minus))
            have hPRM := h120 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
            have hcount := aemeasurable_count_of_poissonRandomMeasure P
              (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              (lebesgueNNReal.prod (levyMeasureTagged.prod
                (bernoulliMeasure Sign.plus Sign.minus p))) hPRM.2 _ hC
              (taggedKilledSlab_intensity_lt_top p t).ne
            simpa using hcount)
      have hKillTail (t : ℝ≥0) : P {ω | (t : ℝ≥0∞) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} =
          ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := by
        have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
        simpa [rate] using h122out.2.1 t
      have hCutLower (x : ℝ) (hx : 0 < x) :
          ENNReal.ofReal (cBase * Real.exp (-(rateLower + ζ) * x)) ≤
            ∫⁻ ω, (if firstPassageTime (fun u => η u ω) x <
              markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
                {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} then
              ENNReal.ofReal (Real.exp (-ζ * η
                (firstPassageTime (fun u => η u ω) x).toNNReal ω)) else 0) ∂P := by
        let X : Ω → ℝ≥0∞ := fun ω => firstPassageTime (fun u => η u ω) x
        let W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-ζ * η (X ω).toNNReal ω))
        let K : Ω → ℝ≥0∞ := fun ω => markedFirstTime
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
        have hu := ae_firstPassage_ne_top_of_exp_moment_upper P
            (fun x ω => firstPassageTime (fun u => η u ω) x) rate rateLower
            hRateLower (fun x => hXMeas x)
            (fun x y hxy ω => firstPassageTime_mono_level (fun u => η u ω) hxy)
            (by
              intro y hy
              simpa [η, rate, rateLower] using hMom.2 0
                (neg_lt_zero.mpr hRateLower) y hy)
        have hXtop : P {ω | X ω = ⊤} = 0 := by
          simpa [X] using hu x hx
        have hXfinite : ∀ᵐ ω ∂P, X ω ≠ ⊤ := by
          rw [ae_iff]
          simpa using hXtop
        have hXzero : P {ω | X ω = ⊤} = 0 := by
          exact hXtop
        have hWMeas : AEMeasurable W P := by
          have hval := aemeasurable_subordinator_value_at_firstPassageTime P η ν x hx hSub
            (by simpa [X] using hXzero)
          simpa [W, X] using (hval.const_mul (-ζ)).exp.ennreal_ofReal
        have hInd : IndepFun (fun ω => (X ω, W ω)) K P := by
          simpa [X, W, K, η] using (indepFun_firstPassage_weight_of_indep_path
            P η ν K x ζ hx hSub hXzero hPathInd)
        have hfac := weighted_cut_integral_independent_exponential_ennreal P X W K rate
          (hXMeas x) hWMeas hKillMeas hXfinite hInd (by simpa [K] using hKillTail)
        have hmomentMeas : AEMeasurable (fun ω => Real.exp (-rate * (X ω).toReal -
            ζ * η (X ω).toNNReal ω)) P := by
          have hη := aemeasurable_subordinator_value_at_firstPassageTime P η ν x hx hSub
            hXzero
          have hXreal := ENNReal.measurable_toReal.comp_aemeasurable (hXMeas x)
          have harg : AEMeasurable (fun ω => -rate * (X ω).toReal -
              ζ * η (X ω).toNNReal ω) P :=
            (hXreal.const_mul (-rate)).sub (hη.const_mul ζ)
          exact harg.exp
        have hmomentNonneg : 0 ≤ᵐ[P] fun ω => Real.exp (-rate * (X ω).toReal -
            ζ * η (X ω).toNNReal ω) := ae_of_all _ (fun _ => (Real.exp_pos _).le)
        have hfiniteIntegral :
            (∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (X ω).toReal -
              ζ * η (X ω).toNNReal ω)) ∂P) ≠ ⊤ := by
          have hupper := hMomUpper x hx
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [X] using hupper)
        have hmomentInt : Integrable (fun ω => Real.exp (-rate * (X ω).toReal -
            ζ * η (X ω).toNNReal ω)) P :=
          (lintegral_ofReal_ne_top_iff_integrable
            hmomentMeas.aestronglyMeasurable hmomentNonneg).mp hfiniteIntegral
        have hmomentEq :
            (∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (X ω).toReal -
              ζ * η (X ω).toNNReal ω)) ∂P) =
              ENNReal.ofReal (∫ ω, Real.exp (-rate * (X ω).toReal -
                ζ * η (X ω).toNNReal ω) ∂P) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal hmomentInt hmomentNonneg
        have hfactorEq :
            ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (-rate * (X ω).toReal)) ∂P =
              ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (X ω).toReal -
                ζ * η (X ω).toNNReal ω)) ∂P := by
          apply lintegral_congr_ae
          filter_upwards with ω
          simp only [W]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [← Real.exp_add (-ζ * η (X ω).toNNReal ω) (-rate * (X ω).toReal)]
          congr 1
          ring_nf
        have hMomentLowerAt := hMomentLower x hx
        have hfacLower : ENNReal.ofReal (cBase * Real.exp (-(rateLower + ζ) * x)) ≤
            ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (-rate * (X ω).toReal)) ∂P := by
          rw [hfactorEq, hmomentEq]
          exact ENNReal.ofReal_le_ofReal hMomentLowerAt
        rw [← hfac] at hfacLower
        simpa [X, K, W] using hfacLower
      have hExpBase : 0 < Real.exp (-(rateLower + ζ)) := Real.exp_pos _
      refine ⟨cBase * Real.exp (-(rateLower + ζ)), mul_pos hcBase hExpBase, ?_⟩
      intro ε hε
      let δ : Set.Ioi (0 : ℝ) := ⟨(ε : ℝ) * Real.exp (-1), mul_pos ε.2 (Real.exp_pos _)⟩
      let x : ℝ := -Real.log (δ : ℝ)
      have hexpOne : Real.exp (-1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have hδle : (δ : ℝ) ≤ (ε : ℝ) := by
        dsimp [δ]
        exact mul_le_of_le_one_right ε.2.le hexpOne
      have hδlt : (δ : ℝ) < 1 := by
        calc
          (δ : ℝ) = (ε : ℝ) * Real.exp (-1) := rfl
          _ < (ε : ℝ) := mul_lt_of_lt_one_right ε.2
            (Real.exp_lt_one_iff.mpr (by norm_num))
          _ ≤ 1 := hε
      have hx : 0 < x := by
        dsimp [x]
        exact neg_pos.mpr (Real.log_neg δ.2 hδlt)
      have hPassPower :
          ENNReal.ofReal (cBase * Real.exp (-(rateLower + ζ) * x)) ≤
            ∫⁻ ω, (if firstPassageTime (fun u => η u ω) x <
              markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
                {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} then
              ENNReal.ofReal (Real.exp (-ζ * η
                (firstPassageTime (fun u => η u ω) x).toNNReal ω)) else 0) ∂P := hCutLower x hx
      have hSurvive := ae_tagged_survival_fragment_power_ge_selected_firstPassage_exponential_of_gates
        P p hp0 hp1 e s U he_meas he hs hes hU hUind δ ζ hζ h119 h120 h122
      have hδcompare : ∀ᵐ ω ∂P,
          (if firstPassageTime (fun u => η u ω) x <
            markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} then
            Real.exp (-ζ * η (firstPassageTime (fun u => η u ω) x).toNNReal ω) else 0) ≤
          (if (taggedHittingTime (e ω) (U ω) δ : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) δ) ^ ζ else 0) := by
        filter_upwards [ae_taggedSurvival_iff_selectedPassage_of_gates
          P p hp0 hp1 e s U he_meas he hs hes hU hUind δ h119 h120 h122,
          hSurvive] with ω hsurv hbound
        by_cases hs : (taggedHittingTime (e ω) (U ω) δ : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω)
        · have hp := hsurv.mp hs
          have hb := hbound hs
          simpa [η, x, hs, hp] using hb
        · have hp : ¬ firstPassageTime (fun u => η u ω) x <
              markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
                {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
            intro hp
            exact hs (hsurv.mpr hp)
          simp [hs, hp]
      have hδIntegrable := tagged_first_moment_integrable_of_aemeasurable P e s U δ ζ hζ _
        (aemeasurable_tagged_first_moment_integrand P e s U p he_meas hs hU δ ζ hζ) rfl
      have hεIntegrable := tagged_first_moment_integrable_of_aemeasurable P e s U
        ⟨ε, ε.2⟩ ζ hζ _
        (aemeasurable_tagged_first_moment_integrand P e s U p he_meas hs hU
          ⟨ε, ε.2⟩ ζ hζ) rfl
      have hLinCompare :
          ∫⁻ ω, (if firstPassageTime (fun u => η u ω) x <
            markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} then
            ENNReal.ofReal (Real.exp (-ζ * η
              (firstPassageTime (fun u => η u ω) x).toNNReal ω)) else 0) ∂P ≤
          ∫⁻ ω, ENNReal.ofReal (if (taggedHittingTime (e ω) (U ω) δ : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) δ) ^ ζ else 0) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hδcompare] with ω hω
        by_cases hs : firstPassageTime (fun u => η u ω) x <
            markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
        · simpa [hs] using ENNReal.ofReal_le_ofReal hω
        · simp [hs]
      have hδlower : ENNReal.ofReal (cBase *
          Real.exp (-(rateLower + ζ) * x)) ≤ ENNReal.ofReal
            (∫ ω, (if (taggedHittingTime (e ω) (U ω) δ : EReal) <
              taggedKillingHeight (e ω) (s ω) (U ω) then
              taggedFragmentLength (e ω) (U ω)
                (taggedHittingTime (e ω) (U ω) δ) ^ ζ else 0) ∂P) := by
        have hδreal := hPassPower.trans hLinCompare
        have hnonneg : 0 ≤ᵐ[P] fun ω => if
            (taggedHittingTime (e ω) (U ω) δ : EReal) <
              taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) δ) ^ ζ else 0 := by
          filter_upwards with ω
          by_cases h : (taggedHittingTime (e ω) (U ω) δ : EReal) <
              taggedKillingHeight (e ω) (s ω) (U ω)
          · simpa [h] using (Real.rpow_nonneg
              (show 0 ≤ taggedFragmentLength (e ω) (U ω)
                (taggedHittingTime (e ω) (U ω) δ) from ENNReal.toReal_nonneg) ζ)
          · simp [h]
        have hδeq := ofReal_integral_eq_lintegral_ofReal hδIntegrable hnonneg
        rw [hδeq]
        exact hδreal
      have hδlowerReal : cBase * Real.exp (-(rateLower + ζ) * x) ≤
          ∫ ω, (if (taggedHittingTime (e ω) (U ω) δ : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) δ) ^ ζ else 0) ∂P :=
        (by
          have hiff := (ENNReal.ofReal_le_ofReal_iff').mp hδlower
          rcases hiff with h | h
          · exact h
          · have hpos : 0 < cBase * Real.exp (-(rateLower + ζ) * x) := by positivity
            linarith)
      have hεlower := tagged_first_moment_integral_mono_epsilon P e s U δ
        ⟨ε, ε.2⟩ ζ hζ hδle hδIntegrable hεIntegrable
      have hscale : Real.exp (-(rateLower + ζ) * x) =
          (ε : ℝ) ^ (rateLower + ζ) * Real.exp (-(rateLower + ζ)) := by
        dsimp [x]
        rw [passage_exponential_eq_threshold_rpow δ.1 δ.2]
        rw [show (δ : ℝ) = (ε : ℝ) * Real.exp (-1) from rfl]
        rw [Real.mul_rpow ε.2.le (Real.exp_pos (-1)).le]
        rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
        rw [Real.rpow_def_of_pos ε.2]
        congr 1
        ring_nf
      calc
        (cBase * Real.exp (-(rateLower + ζ))) * (ε : ℝ) ^
            (ζ + lambdaLower p')
            = cBase * ((ε : ℝ) ^ (rateLower + ζ) *
                Real.exp (-(rateLower + ζ))) := by
              rw [add_comm ζ (lambdaLower p')]
              ring
        _ = cBase * Real.exp (-(rateLower + ζ) * x) := by rw [hscale]
        _ ≤ ∫ ω, (if (taggedHittingTime (e ω) (U ω) δ : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) δ) ^ ζ else 0) ∂P := hδlowerReal
        _ ≤ ∫ ω, (if (taggedHittingTime (e ω) (U ω) ⟨ε, ε.2⟩ : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω) then
            taggedFragmentLength (e ω) (U ω)
              (taggedHittingTime (e ω) (U ω) ⟨ε, ε.2⟩) ^ ζ else 0) ∂P := hεlower
    rcases hLower with ⟨c, hc, hLower⟩
    exact ⟨c, hc, hLower, hUpper⟩

end LISPowerLaw.Proofs.KillingEstimates

end
