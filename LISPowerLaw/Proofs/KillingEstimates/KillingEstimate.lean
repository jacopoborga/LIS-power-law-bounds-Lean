module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.KillingEstimates.ExponentIntegrability
public import LISPowerLaw.Proofs.KillingEstimates.ExponentialPassage
public import LISPowerLaw.Proofs.KillingEstimates.FirstPassageMeasurable
public import LISPowerLaw.Proofs.KillingEstimates.PassageFinite
public import LISPowerLaw.Proofs.KillingEstimates.PoissonCountMeasurable
public import LISPowerLaw.Proofs.KillingEstimates.MarkedFirstTimeMeasurable

/-! T153 applies Lemma 2.5 to the selected Lamperti subordinator and transfers its passage bounds
through the killing time and the Lamperti representation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

theorem prop_estimate_killing_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (h115 : GateStatements.phiS_eq_levyMeasureSelected)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h121 : GateStatements.taggedXi_selected_killing.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u})
    (h127 : GateStatements.lem2_5_asymptotics_subordinator.{u}) :
    (∀ ε : Set.Ioi (0 : ℝ), P {ω |
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω))} ≤ ENNReal.ofReal
          ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
      ENNReal.ofReal (c * (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) ≤ P {ω |
        ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω))} := by
  classical
  have hEU : IndepFun (fun ω t => e ω t) U P := by
    convert (hUind.comp measurable_id measurable_fst).symm using 1 <;> funext ω <;> rfl
  have h119out := h119 P e U he_meas he hU hEU
  have h120out := h120 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have h121out := h121 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  obtain ⟨hXiFinite, hXiSub, hFragment⟩ := h119out
  obtain ⟨hXiMarked, hPRM⟩ := h120out
  obtain ⟨hSelectedSub, hKilledSub, hSelectedKilledInd⟩ := h121out
  obtain ⟨hKillEquiv, hKillTail, hKillInd⟩ := h122out
  let η : ℝ≥0 → Ω → ℝ := fun u ω =>
    (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
  let ν : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected ⟨p, hp0, hp1⟩
  let lam : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let lamStar : ℝ := lambdaLower ⟨p, hp0, hp1⟩
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlamStar : 0 < lamStar := by
    dsimp [lamStar]
    exact (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1
  have hlamStarHalf : lamStar < 1 / 2 := by
    dsimp [lamStar]
    exact (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.2
  obtain ⟨hν, hval, hext⟩ := selected_killing_exponent p hp0 hp1 h115
  have hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      (x : ℝ) * Real.exp (lamStar * (x : ℝ))) ν :=
    selected_levy_derivative_integrable ⟨p, hp0, hp1⟩ lamStar hlamStar hlamStarHalf
  have hMoment :
      (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x →
        c * Real.exp (-(lamStar + b) * x) ≤
          ∫ ω, Real.exp (-lam * (firstPassageTime (fun u => η u ω) x).toReal -
            b * η (firstPassageTime (fun u => η u ω) x).toNNReal ω) ∂P) ∧
      ∀ b : ℝ, -lamStar < b → ∀ x : ℝ, 0 < x →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * (firstPassageTime (fun u => η u ω) x).toReal -
            b * η (firstPassageTime (fun u => η u ω) x).toNNReal ω)) ∂P ≤
          ENNReal.ofReal (Real.exp (-(lamStar + b) * x)) := by
    have hSub : IsSubordinatorWithLevyMeasure η P ν := by
      simpa [η, ν] using hSelectedSub
    exact h127 P η ν hSub hν lam lamStar (le_of_lt hlam) hlamStar hext hval hderiv
  have hSelectedSubPath : IsSubordinatorWithLevyMeasure η P ν := by
    simpa [η, ν] using hSelectedSub
  have hPassMeas (x : ℝ) : AEMeasurable
      (fun ω => firstPassageTime (fun u => η u ω) x) P :=
    aemeasurable_firstPassageTime_of_subordinator P η ν x hSelectedSubPath
  have hPassFinite (x : ℝ) (hx : 0 < x) :
      P {ω | firstPassageTime (fun u => η u ω) x = ⊤} = 0 := by
    have hfiniteAll := ae_firstPassage_ne_top_of_exp_moment_upper P
      (fun x ω => firstPassageTime (fun u => η u ω) x) lam lamStar hlamStar
      hPassMeas
      (fun x y hxy ω => firstPassageTime_mono_level (fun u => η u ω) hxy)
      (by
        intro x hx
        simpa using hMoment.2 0 (by linarith [hlamStar]) x hx)
    exact hfiniteAll x hx
  have hPassKillInd (x : ℝ) : IndepFun
      (fun ω => firstPassageTime (fun u => η u ω) x)
      (fun ω => markedFirstTime
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) P := by
    have hmono : ∀ᵐ ω ∂P, Monotone (fun t => η t ω) := by
      filter_upwards [hSelectedSubPath.2.1] with ω hω
      exact hω.2.1
    have h := indepFun_firstPassageTime_of_monotone
      (fun ω => markedFirstTime
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
      η x (by simpa [η] using hKillInd)
      hmono
    exact h.symm
  have hKillTimeMeas : AEMeasurable
      (fun ω => markedFirstTime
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
        have hcount := aemeasurable_count_of_poissonRandomMeasure P
          (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          (lebesgueNNReal.prod (levyMeasureTagged.prod
            (bernoulliMeasure Sign.plus Sign.minus p))) hPRM _ hC
          (taggedKilledSlab_intensity_lt_top p t).ne
        simpa using hcount)
  have hPassKillExpectation (x : ℝ) (hx : 0 < x) :
      P {ω | firstPassageTime (fun u => η u ω) x <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} =
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (-lam * (firstPassageTime (fun u => η u ω) x).toReal)) ∂P := by
    let T : Ω → ℝ≥0∞ := fun ω => markedFirstTime
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
    have hfinite : ∀ᵐ ω ∂P, firstPassageTime (fun u => η u ω) x ≠ ⊤ := by
      rw [ae_iff]
      simpa using hPassFinite x hx
    have htail (t : ℝ≥0) : P {ω | (t : ℝ≥0∞) < T ω} =
        ENNReal.ofReal (Real.exp (-lam * (t : ℝ))) := by
      simpa [T, lam] using hKillTail t
    have hInd : IndepFun
        (fun ω => firstPassageTime (fun u => η u ω) x) T P := by
      simpa [T] using hPassKillInd x
    have hLaw := probability_lt_independent_exponential_ennreal P
      (fun ω => firstPassageTime (fun u => η u ω) x) T lam
      (hPassMeas x) hKillTimeMeas hfinite hInd htail
    calc
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-lam * y.toReal)) ∂
          P.map (fun ω => firstPassageTime (fun u => η u ω) x) := hLaw
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
          (-lam * (firstPassageTime (fun u => η u ω) x).toReal)) ∂P := by
        apply lintegral_map'
        · fun_prop
        · exact hPassMeas x
  obtain ⟨cBase, hcBase, hMomentLower⟩ := hMoment.1 0 le_rfl
  have hSelectedPassBounds (x : ℝ) (hx : 0 < x) :
      (P {ω | firstPassageTime (fun u => η u ω) x <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} ≤
        ENNReal.ofReal (Real.exp (-lamStar * x))) ∧
      (ENNReal.ofReal (cBase * Real.exp (-lamStar * x)) ≤
        P {ω | firstPassageTime (fun u => η u ω) x <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}}) := by
    constructor
    · rw [hPassKillExpectation x hx]
      simpa using hMoment.2 0 (by linarith [hlamStar]) x hx
    · let f : Ω → ℝ := fun ω =>
        Real.exp (-lam * (firstPassageTime (fun u => η u ω) x).toReal)
      have hfmeas : AEMeasurable f P := by
        dsimp [f]
        fun_prop
      have hfnn : ∀ᵐ ω ∂P, 0 ≤ f ω := by
        filter_upwards with ω
        exact le_of_lt (Real.exp_pos _)
      have hflinTop : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) < ⊤ := by
        change (∫⁻ ω, ENNReal.ofReal (Real.exp
          (-lam * (firstPassageTime (fun u => η u ω) x).toReal)) ∂P) < ⊤
        rw [← hPassKillExpectation x hx]
        exact (measure_lt_top P _)
      have hfint : Integrable f P := by
        refine ⟨hfmeas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        calc
          ∫⁻ ω, ‖f ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
            apply lintegral_congr_ae
            filter_upwards with ω
            exact Real.eNorm_eq_ofReal (le_of_lt (Real.exp_pos _))
          _ < ⊤ := hflinTop
      have hLower' : cBase * Real.exp (-lamStar * x) ≤ ∫ ω, f ω ∂P := by
        simpa [f] using hMomentLower x hx
      calc
        ENNReal.ofReal (cBase * Real.exp (-lamStar * x)) ≤
            ENNReal.ofReal (∫ ω, f ω ∂P) := ENNReal.ofReal_le_ofReal hLower'
        _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hfint hfnn
        _ = P {ω | firstPassageTime (fun u => η u ω) x <
            markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} :=
          (hPassKillExpectation x hx).symm
  have hRegular : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) :=
    ae_regular_uniform_tag_of_process_independence P e s U he_meas he hU hUind
  have hTagPositive : ∀ᵐ ω ∂P, 0 < e ω (U ω) := by
    filter_upwards [hXiFinite] with ω hω
    exact positive_tag_of_taggedLampertiXi_finite (e ω) (U ω) hω
  have hSurvivalLeSelectedPassage (ε : Set.Ioi (0 : ℝ)) :
      P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} ≤
      P {ω | firstPassageTime (fun u => η u ω) (-Real.log (ε : ℝ)) <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} := by
    apply measure_mono_ae
    filter_upwards [hRegular, hTagPositive, hXiMarked, hFragment, hKillEquiv]
      with ω hreg hpos hXi hfrag hkill
    intro hSurvive
    exact taggedSurvival_implies_selectedPassage (e ω) (s ω) (U ω) ε
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) hSurvive hreg hpos hXi
      (fun h hh0 hhEnd => (hfrag h hh0.le hhEnd).2)
      (fun h hh hhEnd => (hfrag h hh hhEnd).1)
      (fun h hh hhEnd => hkill h hh hhEnd)
  have hXiMono : ∀ᵐ ω ∂P,
      Monotone (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) := by
    filter_upwards [hXiSub.2.1] with ω hω
    exact hω.2.1
  have hSelectedPassLeSurvival (ε : Set.Ioi (0 : ℝ)) :
      P {ω | firstPassageTime (fun u => η u ω) (-Real.log (ε : ℝ)) <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} ≤
      P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} := by
    apply measure_mono_ae
    filter_upwards [hRegular, hTagPositive, hXiMono, hXiMarked, hFragment,
      hKillEquiv] with ω hreg hpos hmono hXi hfrag hkill
    intro hPass
    exact selectedPassage_implies_taggedSurvival_of_area_bound
      (e ω) (s ω) (U ω) ε
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) hPass hXi hpos.le hmono
      (fun u => taggedLampertiXi_toReal_nonneg (e ω) (U ω) u)
      hreg hpos
      (fun h hh0 hhEnd => (hfrag h hh0.le hhEnd).2)
      (fun h hh hhEnd => hkill h hh hhEnd)
  have hSurvivalLower : ∃ c : ℝ, 0 < c ∧
      ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
        ENNReal.ofReal (c * (ε : ℝ) ^ lamStar) ≤
          P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω)} := by
    let c : ℝ := cBase * Real.exp (-lamStar)
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨c, hc, ?_⟩
    intro ε hε1
    let x : ℝ := -Real.log (ε : ℝ)
    have hlog : Real.log (ε : ℝ) ≤ 0 := by
      calc
        Real.log (ε : ℝ) ≤ Real.log 1 := Real.log_le_log ε.2 hε1
        _ = 0 := Real.log_one
    have hx : 0 ≤ x := by dsimp [x]; linarith
    let δ : Set.Ioi (0 : ℝ) := ⟨Real.exp (-(x + 1)), Real.exp_pos _⟩
    have hδx : 0 < -Real.log (δ : ℝ) := by
      have hlogδ : Real.log (δ : ℝ) = -(x + 1) := by simp [δ, Real.log_exp]
      rw [hlogδ]
      linarith
    have hδlog : -Real.log (δ : ℝ) = x + 1 := by
      have hlogδ : Real.log (δ : ℝ) = -(x + 1) := by simp [δ, Real.log_exp]
      rw [hlogδ]
      ring
    have hδle : (δ : ℝ) ≤ (ε : ℝ) := by
      have hex : Real.exp (-x) = (ε : ℝ) := by
        rw [show -x = Real.log (ε : ℝ) by dsimp [x]; ring, Real.exp_log ε.2]
      calc
        (δ : ℝ) = Real.exp (-(x + 1)) := rfl
        _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        _ = (ε : ℝ) := hex
    have hδx' : 0 < x + 1 := by rw [← hδlog]; exact hδx
    have hselected := hSelectedPassBounds (x + 1) hδx'
    have hpassLower : ENNReal.ofReal
        (cBase * Real.exp (-lamStar * (x + 1))) ≤
        P {ω | firstPassageTime (fun u => η u ω) (-Real.log (δ : ℝ)) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} := by
      simpa [hδlog] using hselected.2
    have hpassSurvive := hSelectedPassLeSurvival δ
    have hsurviveMono :
        P {ω | (taggedHittingTime (e ω) (U ω) δ : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)} ≤
        P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)} := by
      apply measure_mono_ae
      filter_upwards with ω hδsurvive
      have htime := taggedHittingTime_mono_threshold (e ω) (U ω)
        (show (δ : ℝ) ≤ (ε : ℝ) from hδle)
      exact lt_of_le_of_lt (by exact_mod_cast htime) hδsurvive
    have hscale : c * (ε : ℝ) ^ lamStar =
        cBase * Real.exp (-lamStar * (x + 1)) := by
      dsimp [c]
      rw [show (ε : ℝ) ^ lamStar = Real.exp (-lamStar * x) by
        dsimp [x]
        exact (exp_neg_mul_neg_log_eq_rpow ε.property).symm]
      calc
        cBase * Real.exp (-lamStar) * Real.exp (-lamStar * x) =
            cBase * (Real.exp (-lamStar) * Real.exp (-lamStar * x)) := by ring
        _ = cBase * Real.exp (-lamStar + -lamStar * x) := by
          rw [(Real.exp_add _ _).symm]
        _ = cBase * Real.exp (-lamStar * (x + 1)) := by
          congr 1
          congr 1
          ring
    calc
      ENNReal.ofReal (c * (ε : ℝ) ^ lamStar) =
          ENNReal.ofReal (cBase * Real.exp (-lamStar * (x + 1))) := by rw [hscale]
      _ ≤ P {ω | firstPassageTime (fun u => η u ω) (-Real.log (δ : ℝ)) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} := hpassLower
      _ ≤ P {ω | (taggedHittingTime (e ω) (U ω) δ : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)} := hpassSurvive
      _ ≤ P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)} := hsurviveMono
  have hSurvivalUpper : ∀ ε : Set.Ioi (0 : ℝ),
      P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)} ≤ ENNReal.ofReal
          ((ε : ℝ) ^ lamStar) := by
    intro ε
    by_cases hε : (ε : ℝ) < 1
    · have hlog : Real.log (ε : ℝ) < 0 := by
        calc
          Real.log (ε : ℝ) < Real.log 1 := Real.log_lt_log ε.2 hε
          _ = 0 := Real.log_one
      have hx : 0 < -Real.log (ε : ℝ) := by linarith
      have hselected := hSelectedPassBounds (-Real.log (ε : ℝ)) hx
      calc
        _ ≤ P {ω | firstPassageTime (fun u => η u ω) (-Real.log (ε : ℝ)) <
            markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} :=
          hSurvivalLeSelectedPassage ε
        _ ≤ ENNReal.ofReal (Real.exp (-lamStar * (-Real.log (ε : ℝ)))) := by
          simpa [lamStar] using hselected.1
        _ = ENNReal.ofReal ((ε : ℝ) ^ lamStar) := by
          congr 1
          exact exp_neg_mul_neg_log_eq_rpow ε.property
    · have hε1 : 1 ≤ (ε : ℝ) := le_of_not_gt hε
      have hpow : 1 ≤ (ε : ℝ) ^ lamStar := Real.one_le_rpow hε1 (le_of_lt hlamStar)
      calc
        _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal ((ε : ℝ) ^ lamStar) := ENNReal.ofReal_le_ofReal hpow
  /- T153 is assembled from the selected-subordinator moment bounds, the independent exponential
     killing identity, and the two pathwise event transfers. -/
  refine ⟨?_, ?_⟩
  · simpa [lamStar] using hSurvivalUpper
  · simpa [lamStar] using hSurvivalLower

end LISPowerLaw.Proofs.KillingEstimates

end
