module

public import LISPowerLaw.Proofs.Lemma25.FirstPassageTilt

public import LISPowerLaw.Proofs.Paper.Asymptotics.PassageAsymptotic
public import LISPowerLaw.Proofs.Paper.Asymptotics.SelectedNonArithmetic
public import LISPowerLaw.Proofs.KillingEstimates.KillingEstimate
public import LISPowerLaw.Frozen.T115_phiS_eq_levyMeasureSelected
public import LISPowerLaw.Frozen.T120_taggedMarkedJumps_poisson
public import LISPowerLaw.Frozen.T121_taggedXi_selected_killing
public import LISPowerLaw.Frozen.T122_taggedKilling_firstTime

/-! Exact selected-passage asymptotics for a tagged excursion. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem selectedKilling_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P) :
    AEMeasurable (fun ω => markedFirstTime
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) P := by
  have hpoissonOut := Gates.taggedMarkedJumps_poisson P p hp0 hp1 e s U
    he_meas he hs hes hU hUind.symm
  apply KillingEstimates.aemeasurable_markedFirstTime_of_counts P
    (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  intro t
  have hY : MeasurableSet {y : Set.Ioi (0 : ℝ) | Real.log 2 < (y : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtypeVal
  have hC : MeasurableSet {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ t ∧ Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} := by
    change MeasurableSet (Set.Iic t ×ˢ
      ({y : Set.Ioi (0 : ℝ) | Real.log 2 < (y : ℝ)} ×ˢ {Sign.minus}))
    exact measurableSet_Iic.prod (hY.prod (measurableSet_singleton Sign.minus))
  have hcount := KillingEstimates.aemeasurable_count_of_poissonRandomMeasure P
    (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
    (lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))) hpoissonOut.2
    {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ t ∧
      Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} hC
    (KillingEstimates.taggedKilledSlab_intensity_lt_top p t).ne
  simpa using hcount

/-- The selected tagged subordinator's passage before its independent killing time has the
exact asymptotic supplied by Lemma 2.5. -/
theorem selectedPassage_isEquivalent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P) :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun x : ℝ => (P {ω | firstPassageTime
          (fun u => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) x <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}}).toReal)
        (fun x => c * Real.exp (-lambdaLower ⟨p, hp0, hp1⟩ * x)) := by
  let η : ℝ≥0 → Ω → ℝ := fun u ω =>
    (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
  let ν : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected ⟨p, hp0, hp1⟩
  let a : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let aStar : ℝ := lambdaLower ⟨p, hp0, hp1⟩
  have hUind' : IndepFun (fun ω => ((fun t => e ω t), s ω)) U P := hUind.symm
  have hSubOut := Gates.taggedXi_selected_killing P p hp0 hp1 e s U
    he_meas he hs hes hU hUind'
  have hSub : IsSubordinatorWithLevyMeasure η P ν := by
    simpa [η, ν] using hSubOut.1
  have hEta : IsSubordinatorWithDriftAndLevyMeasure η P 0 ν := by
    refine ⟨hSub.1, hSub.2.1, ⟨hSub.2.2.1, hSub.2.2.2.1⟩, ?_⟩
    intro t q hq
    simpa using hSub.2.2.2.2 t q hq
  have hνdata := KillingEstimates.selected_killing_exponent p hp0 hp1
    LISPowerLaw.phiS_eq_levyMeasureSelected
  have hν : ν ≠ 0 := by simpa [ν] using hνdata.1
  have hval : (0 : ℝ) * (-aStar) +
      (∫ x, 1 - Real.exp (aStar * (x : ℝ)) ∂ν) = -a := by
    simpa [a, aStar, ν] using hνdata.2.1
  have hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * (x : ℝ)) - 1) ν := by
    simpa [aStar, ν] using hνdata.2.2
  have hstar : 0 < aStar := by
    dsimp [aStar]
    exact (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1
  have hstarHalf : aStar < 1 / 2 := by
    dsimp [aStar]
    exact (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.2
  have hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      (x : ℝ) * Real.exp (aStar * (x : ℝ))) ν :=
    KillingEstimates.selected_levy_derivative_integrable ⟨p, hp0, hp1⟩
      aStar hstar hstarHalf
  have hnonarith : IsNonArithmeticLevyPair 0 ν := by
    simpa [ν] using selectedLevy_nonArithmetic ⟨p, hp0, hp1⟩ hν
  let T : Ω → ℝ≥0∞ := fun ω => markedFirstTime
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  have hkillOut := Gates.taggedKilling_firstTime P p hp0 hp1 e s U
    he_meas he hs hes hU hUind'
  have hTtail : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < T ω} = ENNReal.ofReal (Real.exp (-a * (t : ℝ))) := by
    simpa [T, a] using hkillOut.2.1
  have hTmeas := selectedKilling_measurable P p hp0 hp1 e s U he_meas he hs hes hU hUind
  have hPassMeas (x : ℝ) : AEMeasurable (fun ω => firstPassageTime
      (fun u => η u ω) x) P :=
    KillingEstimates.aemeasurable_firstPassageTime_of_subordinator P η ν x hSub
  have hPassFinite : ∀ x : ℝ, 0 < x → P
      {ω | firstPassageTime (fun u => η u ω) x = ⊤} = 0 :=
    fun x _ => Lemma25.firstPassage_finite_ae P η ν hSub hν x
  have hInd (x : ℝ) : IndepFun (fun ω => firstPassageTime
      (fun u => η u ω) x) T P := by
    have hmono : ∀ᵐ ω ∂P, Monotone (fun t => η t ω) := by
      filter_upwards [hSub.2.1] with ω hω
      exact hω.2.1
    exact (KillingEstimates.indepFun_firstPassageTime_of_monotone
      T η x hkillOut.2.2 hmono).symm
  simpa [η, a, aStar] using independent_exponential_passage_isEquivalent
    P η 0 ν hEta hnonarith hν a aStar (by dsimp [a]; have := sub_pos.mpr hp1; positivity) hstar
    hext hval hderiv T hTmeas hTtail hPassMeas hPassFinite hInd

end LISPowerLaw.Proofs.Paper.Asymptotics

end
