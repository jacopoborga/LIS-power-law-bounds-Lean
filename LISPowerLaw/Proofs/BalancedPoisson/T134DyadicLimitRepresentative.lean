module

public import LISPowerLaw.Proofs.BalancedPoisson.T134IncrementIntegrability
public import LISPowerLaw.Proofs.BalancedPoisson.T134CountNat
public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicLimit

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

theorem ae_firstPassage_eq_of_uniform_ae_path_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hXY : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) :
    (fun ω => firstPassageTime (fun t => Y t ω) a) =ᵐ[P]
      fun ω => firstPassageTime (fun t => X t ω) a := by
  filter_upwards [hXY] with ω hω
  have hfun : (fun t => Y t ω) = (fun t => X t ω) := funext hω
  rw [hfun]
theorem HasStatIndepIncrements.dyadic_count_probability_le_of_stopped_bound_rep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X C : ℝ≥0 → Ω → ℝ)
    (hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P)
    (ε κ γ : ℝ) (hε : 0 < ε) (hκ : 0 ≤ κ) (hγ : γ < 0)
    (hXzero : ∀ ω, X 0 ω = 0) (hCzero : ∀ ω, C 0 ω = 0)
    (hreg : ∀ᵐ ω ∂P,
      Monotone (fun t => X t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t))
    (hDstrong : ∀ j n, StronglyMeasurable (dyadicPairIncrement X C j n))
    (hRint : ∀ j n, Integrable (dyadicExpIncrementFactor X C j κ γ n) P)
    (hMInt : ∀ j n, Integrable (dyadicExpIncrementProduct X C j κ γ n) P)
    (hMoment : ∀ j : ℕ, ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂
      (P.map (fun ω => (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
        C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1)
    (hSigma : ∀ j : ℕ, SigmaFiniteFiltration P
      (Filtration.natural (dyadicPairIncrement X C j) (hDstrong j)))
    (S : Ω → ℝ≥0∞) (hSmeas : Measurable S)
    (hSeq : S =ᵐ[P] fun ω =>
      firstPassageTime (fun t => X t ω) (Real.log (1 / ε)))
    (hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    (hlevel : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      Real.log (1 / ε) ≤ X (S ω).toNNReal ω)
    (N : Ω → ℕ) (hN : Measurable N)
    (hNvalue : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      (N ω : ℝ) = C (S ω).toNNReal ω)
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (hfeq : ∀ j ω, f j ω = if dyadicSampledFirstCrossing X j
        (Real.log (1 / ε)) ω = ⊤ then 0 else ENNReal.ofReal (Real.exp
          (κ * X ((((dyadicSampledFirstCrossing X j
            (Real.log (1 / ε)) ω).untopA + 1 : ℕ) : ℝ≥0) /
              (2 : ℝ≥0) ^ j) ω +
           γ * C ((((dyadicSampledFirstCrossing X j
            (Real.log (1 / ε)) ω).untopA + 1 : ℕ) : ℝ≥0) /
              (2 : ℝ≥0) ^ j) ω)))
    (m : ℕ) :
    P {ω | firstPassageTime (fun t => X t ω) (Real.log (1 / ε)) ≠ ⊤ ∧
      (N ω : ℝ) ≤ m} ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * ε ^ κ) := by
  have hstop := HasStatIndepIncrements.dyadicExpIncrementProduct_finitePassage_lintegral_le
    X C P hXC (Real.log (1 / ε)) κ γ hXzero hCzero hreg hDstrong hRint hMInt
    hMoment hSigma f hf hfeq
  have hstopS : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) ∂P ≤ 1 := by
    calc
      _ = ∫⁻ ω, (if firstPassageTime
          (fun t => X t ω) (Real.log (1 / ε)) = ⊤ then 0 else
        ENNReal.ofReal (Real.exp
          (κ * X (firstPassageTime
            (fun t => X t ω) (Real.log (1 / ε))).toNNReal ω +
           γ * C (firstPassageTime
            (fun t => X t ω) (Real.log (1 / ε))).toNNReal ω))) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hSeq] with ω hω
          simp [hω]
      _ ≤ 1 := hstop
  have hcount := measure_finitePart_natCount_le_of_stopped_exp_bound_log
    P S hSmeas N hN X C ε κ γ hε hκ hγ hSfinite hlevel hNvalue hstopS m
  apply (measure_mono_ae ?_).trans hcount
  filter_upwards [hSeq] with ω hω
  simp [hω]

/- The sampled crossing exponential used in the dyadic passage argument is
measurable: the crossing is a stopping time, and the exponential product is
strongly adapted to the increment filtration. -/
set_option linter.style.haveILetI false in
theorem exists_measurable_dyadicCrossingExpProduct
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X C : ℝ≥0 → Ω → ℝ)
    (hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P)
    (κ γ a : ℝ) (hXzero : ∀ ω, X 0 ω = 0) (hCzero : ∀ ω, C 0 ω = 0)
    (hDstrong : ∀ j n, StronglyMeasurable (dyadicPairIncrement X C j n))
    (hRint : ∀ j n, Integrable (dyadicExpIncrementFactor X C j κ γ n) P)
    (hMInt : ∀ j n, Integrable (dyadicExpIncrementProduct X C j κ γ n) P)
    (hMoment : ∀ j : ℕ, ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂
      (P.map (fun ω => (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
        C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1)
    (hSigma : ∀ j : ℕ, SigmaFiniteFiltration P
      (Filtration.natural (dyadicPairIncrement X C j) (hDstrong j))) :
    ∃ f : ℕ → Ω → ℝ≥0∞,
      (∀ j, Measurable (f j)) ∧
      (∀ j ω, f j ω = if dyadicSampledFirstCrossing X j
          a ω = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (κ * X ((((dyadicSampledFirstCrossing X j
          a ω).untopA + 1 : ℕ) : ℝ≥0) /
            (2 : ℝ≥0) ^ j) ω +
         γ * C ((((dyadicSampledFirstCrossing X j
          a ω).untopA + 1 : ℕ) : ℝ≥0) /
            (2 : ℝ≥0) ^ j) ω))) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    if dyadicSampledFirstCrossing X j
        a ω = ⊤ then 0 else
      ENNReal.ofReal (dyadicExpIncrementProduct X C j κ γ
        (dyadicSampledFirstCrossing X j
          a ω).untopA ω)
  refine ⟨f, ?_, ?_⟩
  · intro j
    let F := Filtration.natural (dyadicPairIncrement X C j) (hDstrong j)
    let τ : Ω → WithTop ℕ := dyadicSampledFirstCrossing X j
      a
    have hτ : IsStoppingTime F τ :=
      dyadic_sampled_firstCrossing_isStoppingTime X C j hXzero hCzero
        (hDstrong j) a
    have hτmeas : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
    letI : SigmaFiniteFiltration P F := hSigma j
    have hM := HasStatIndepIncrements.dyadicExpIncrementProduct_supermartingale_pairFiltration
      X C P hXC j κ γ (hDstrong j) (hRint j) (hMInt j) (hMoment j)
    have hprog : IsStronglyProgressive F (dyadicExpIncrementProduct X C j κ γ) :=
      hM.stronglyAdapted.isStronglyProgressive_of_discrete
    have hstopmeas : Measurable
        (stoppedValue (dyadicExpIncrementProduct X C j κ γ) τ) :=
      (measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl
    have hf : Measurable (f j) := by
      have hite : Measurable (fun ω =>
          if τ ω = ⊤ then (0 : ℝ≥0∞) else
            ENNReal.ofReal (stoppedValue
              (dyadicExpIncrementProduct X C j κ γ) τ ω)) := by
        apply Measurable.ite
          (measurableSet_eq_fun hτmeas measurable_const)
        · exact measurable_const
        · exact ENNReal.measurable_ofReal.comp hstopmeas
      simpa [f, τ, stoppedValue] using hite
    exact hf
  · intro j ω
    by_cases htop : dyadicSampledFirstCrossing X j
        a ω = ⊤
    · simp [f, htop]
    · simp only [f, htop, ↓reduceIte]
      congr 2
      exact dyadicExpIncrementProduct_eq_exp_endpoint_of_zero
        X C j (dyadicSampledFirstCrossing X j
          a ω).untopA κ γ
        hXzero hCzero ω

/-- Dyadic stopping and the measurable sampled products imply the finite
passage count tail bound for any measurable representative of the passage. -/
theorem HasStatIndepIncrements.dyadic_count_probability_le_of_stopped_bound_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X C : ℝ≥0 → Ω → ℝ)
    (hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P)
    (ε κ γ : ℝ) (hε : 0 < ε) (hκ : 0 ≤ κ) (hγ : γ < 0)
    (hXzero : ∀ ω, X 0 ω = 0) (hCzero : ∀ ω, C 0 ω = 0)
    (hreg : ∀ᵐ ω ∂P,
      Monotone (fun t => X t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t))
    (hDstrong : ∀ j n, StronglyMeasurable (dyadicPairIncrement X C j n))
    (hRint : ∀ j n, Integrable (dyadicExpIncrementFactor X C j κ γ n) P)
    (hMInt : ∀ j n, Integrable (dyadicExpIncrementProduct X C j κ γ n) P)
    (hMoment : ∀ j : ℕ, ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂
      (P.map (fun ω => (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
        C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1)
    (S : Ω → ℝ≥0∞) (hSmeas : Measurable S)
    (hSeq : S =ᵐ[P] fun ω =>
      firstPassageTime (fun t => X t ω) (Real.log (1 / ε)))
    (hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    (hlevel : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      Real.log (1 / ε) ≤ X (S ω).toNNReal ω)
    (N : Ω → ℕ) (hN : Measurable N)
    (hNvalue : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      (N ω : ℝ) = C (S ω).toNNReal ω)
    (m : ℕ) :
    P {ω | firstPassageTime (fun t => X t ω) (Real.log (1 / ε)) ≠ ⊤ ∧
      (N ω : ℝ) ≤ m} ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * ε ^ κ) := by
  have hSigma : ∀ j : ℕ, SigmaFiniteFiltration P
      (Filtration.natural (dyadicPairIncrement X C j) (hDstrong j)) := by
    intro j
    exact sigmaFinite_dyadicPairNaturalFiltration P X C j (hDstrong j)
  obtain ⟨f, hf, hfeq⟩ := exists_measurable_dyadicCrossingExpProduct
    P X C hXC κ γ (Real.log (1 / ε)) hXzero hCzero hDstrong hRint hMInt
      hMoment hSigma
  exact HasStatIndepIncrements.dyadic_count_probability_le_of_stopped_bound_rep
    P X C hXC ε κ γ hε hκ hγ hXzero hCzero hreg hDstrong hRint hMInt
    hMoment hSigma S hSmeas hSeq hSfinite hlevel N hN hNvalue f hf hfeq m
/-- For each fixed negative tilt, the small balanced-cell event is bounded
by the dyadic stopped-exponential estimate. -/
theorem t134_smallBalancedCell_probability_le_fixed_gamma_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (γ : Set.Iio (0 : ℝ))
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u})
    (h132 : GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε} ≤
      ENNReal.ofReal
        (Real.exp (-((γ : ℝ) * (m : ℝ))) *
          ε ^ kappaStar ⟨p, hp0, hp1⟩ γ r) := by
  obtain ⟨Y, hEq, hzero, hXC, hDstrong, hreg, hRint, hMInt, hMoment⟩ :=
    t134DyadicStoppingInputs_of_gates P p hp0 hp1 e s U he_meas he hs hes
      hU hU_ind r γ h116 h119 h120 h124 h125
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω).1
  let C : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω).2
  let X₀ : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedLampertiXi (e ω) (U ω) t).toReal
  let C₀ : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  have hEq' : ∀ᵐ ω ∂P, ∀ t, Y t ω = (X₀ t ω, C₀ t ω) := hEq
  have hXEq : ∀ᵐ ω ∂P, ∀ t, X t ω = X₀ t ω := by
    filter_upwards [hEq'] with ω hω
    intro t
    exact congrArg Prod.fst (hω t)
  have hCEq : ∀ᵐ ω ∂P, ∀ t, C t ω = C₀ t ω := by
    filter_upwards [hEq'] with ω hω
    intro t
    exact congrArg Prod.snd (hω t)
  obtain ⟨S, hS, hgood, N, hN, hNvalue, hSraw⟩ :=
    exists_measurable_nat_taggedBandCount_at_passage_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r ε h119 h120 h124
  have hpass : (fun ω => firstPassageTime (fun t => X t ω)
      (Real.log (1 / ε))) =ᵐ[P]
      fun ω => firstPassageTime (fun t => X₀ t ω) (Real.log (1 / ε)) :=
    ae_firstPassage_eq_of_uniform_ae_path_eq P X₀ X
      (Real.log (1 / ε)) hXEq
  have hSeq : S =ᵐ[P] fun ω => firstPassageTime
      (fun t => X t ω) (Real.log (1 / ε)) := hSraw.trans hpass.symm
  have hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤ := hgood.mono fun ω hω => hω.1
  have hlevel : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      Real.log (1 / ε) ≤ X (S ω).toNNReal ω := by
    filter_upwards [hgood, hXEq] with ω hω hXω
    intro _
    rw [hXω]
    exact hω.2
  have hNvalue' : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      (N ω : ℝ) = C (S ω).toNNReal ω := by
    filter_upwards [hNvalue, hCEq] with ω hNω hCω
    intro hfin
    rw [hCω (S ω).toNNReal]
    exact hNω
  have hcount := ae_small_balancedCell_implies_firstPassage_bandCount_le
    p hp0 hp1 P e s U he_meas he hs hes hU hU_ind r m hm ε hε1 h119 h132
  have hincl : ∀ᵐ ω ∂P,
      (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε →
        firstPassageTime (fun t => X t ω) (Real.log (1 / ε)) ≠ ⊤ ∧
          (N ω : ℝ) ≤ (m : ℝ) := by
    filter_upwards [hcount, hSraw, hSeq, hNvalue] with
      ω hcountω hSrawω hSeqω hNω
    intro hsmall
    have hraw := hcountω hsmall
    have hSrawEq : S ω = firstPassageTime (fun t => X₀ t ω)
        (Real.log (1 / ε)) := hSrawω
    have hSeqEq : S ω = firstPassageTime (fun t => X t ω)
        (Real.log (1 / ε)) := hSeqω
    have hfinite : firstPassageTime (fun t => X t ω)
        (Real.log (1 / ε)) ≠ ⊤ := by
      rw [← hSeqEq, hSrawEq]
      exact hraw.1
    have hNle : (N ω : ℝ) ≤ (m : ℝ) := by
      have hnv := hNω
      rw [hSrawEq] at hnv
      rw [hnv]
      exact hraw.2
    exact ⟨hfinite, hNle⟩
  have htail := HasStatIndepIncrements.dyadic_count_probability_le_of_stopped_bound_measurable
    P X C hXC ε (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) hε0
    (le_of_lt (kappaStar_spec ⟨p, hp0, hp1⟩ γ r).choose.1) γ.2
    (fun ω => by simpa [X] using congrArg Prod.fst (hzero ω))
    (fun ω => by simpa [C] using congrArg Prod.snd (hzero ω)) hreg hDstrong
    hRint hMInt hMoment S hS hSeq hSfinite hlevel N hN hNvalue' m
  calc
    P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε} ≤
        P {ω | firstPassageTime (fun t => X t ω) (Real.log (1 / ε)) ≠ ⊤ ∧
          (N ω : ℝ) ≤ (m : ℝ)} := by
      apply measure_mono_ae
      filter_upwards [hincl] with ω hω
      exact hω
    _ ≤ ENNReal.ofReal
        (Real.exp (-((γ : ℝ) * (m : ℝ))) *
          ε ^ kappaStar ⟨p, hp0, hp1⟩ γ r) := htail

theorem prop_second_step2_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u})
    (h132 : GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε} ≤
      ⨅ γ : Set.Iio (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(γ : ℝ) * m) *
          ε ^ kappaStar ⟨p, hp0, hp1⟩ γ r) := by
  apply le_iInf
  intro γ
  simpa [neg_mul] using
    t134_smallBalancedCell_probability_le_fixed_gamma_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r m hm ε hε0 hε1 γ
      h116 h119 h120 h124 h125 h132

end LISPowerLaw.Proofs.BalancedPoisson

end
