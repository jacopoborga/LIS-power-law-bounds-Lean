module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.KillingEstimates.ExponentIntegrability
public import LISPowerLaw.Proofs.KillingEstimates.SelectedMeasureIntegral
public import LISPowerLaw.Proofs.KillingEstimates.PassageMoment
public import LISPowerLaw.Proofs.KillingEstimates.KillingSurvivalFactorization
public import LISPowerLaw.Proofs.KillingEstimates.FirstPassageMeasurable
public import LISPowerLaw.Proofs.KillingEstimates.PassageFinite
public import LISPowerLaw.Proofs.KillingEstimates.PoissonCountMeasurable
public import LISPowerLaw.Proofs.KillingEstimates.MarkedFirstTimeMeasurable
public import LISPowerLaw.Proofs.KillingEstimates.TaggedFirstMomentMeasurability

/-!
T154 decomposes into four steps: identify the selected Lévy exponent from its density, identify
the fragment at first passage with the subordinator overshoot, apply T127 at `b = ζ`, and transfer
the bounds from passage level `-log ε` to powers of `ε`. The integrability conjunct follows from
the bounded tagged fragment factor on the survival event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

/-- Tagged hitting heights are nonnegative by their defining infimum. -/
theorem taggedHittingTime_nonneg (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ)) :
    0 ≤ taggedHittingTime e t ε := by
  unfold taggedHittingTime
  apply le_csInf (taggedHittingTime_set_nonempty e t ε).1
  intro h hh
  exact hh.1.le

/-- Paths equal before killing have the same first-passage time if both passages precede killing. -/
theorem firstPassageTime_eq_of_eq_before_killing
    (ξ η : ℝ≥0 → ℝ) (x : ℝ) (K : ℝ≥0∞)
    (hEq : ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < K → ξ u = η u)
    (hξ : firstPassageTime ξ x < K) (hη : firstPassageTime η x < K) :
    firstPassageTime ξ x = firstPassageTime η x := by
  apply le_antisymm
  · by_contra hnot
    have hlt : firstPassageTime η x < firstPassageTime ξ x := lt_of_not_ge hnot
    obtain ⟨u, hu0, hux, huτ⟩ :=
      (firstPassageTime_lt_iff_exists_crossing η x (firstPassageTime ξ x)).mp hlt
    have huK : (u : ℝ≥0∞) < K := lt_trans huτ hξ
    have hux' : x < ξ u := by simpa [hEq u hu0 huK] using hux
    have hcontr := (firstPassageTime_lt_iff_exists_crossing ξ x
      (firstPassageTime ξ x)).2 ⟨u, hu0, hux', huτ⟩
    exact (lt_irrefl _) hcontr
  · by_contra hnot
    have hlt : firstPassageTime ξ x < firstPassageTime η x := lt_of_not_ge hnot
    obtain ⟨u, hu0, hux, huτ⟩ :=
      (firstPassageTime_lt_iff_exists_crossing ξ x (firstPassageTime η x)).mp hlt
    have huK : (u : ℝ≥0∞) < K := lt_trans huτ hη
    have hux' : x < η u := by simpa [hEq u hu0 huK] using hux
    have hcontr := (firstPassageTime_lt_iff_exists_crossing η x
      (firstPassageTime η x)).2 ⟨u, hu0, hux', huτ⟩
    exact (lt_irrefl _) hcontr

/-- A measurable function valued in `[0,1]` is integrable on a probability space. -/
theorem integrable_of_aemeasurable_mem_unit_interval
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : AEMeasurable f P)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) : Integrable f P := by
  apply Integrable.mono_nonneg (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall h0
  · exact Filter.Eventually.of_forall h1

/-- A bounded nonnegative integrand supported on an event has expectation at most
its bound times the probability of that event. -/
theorem integral_le_bound_mul_measure_of_support
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (hA : NullMeasurableSet A P) (f : Ω → ℝ) (B : ℝ)
    (hf : Integrable f P)
    (h_bound : ∀ ω ∈ A, f ω ≤ B)
    (h_zero : ∀ ω ∉ A, f ω = 0) :
    ∫ ω, f ω ∂P ≤ B * (P A).toReal := by
  let g : Ω → ℝ := A.indicator (fun _ => B)
  have hg : Integrable g P := by
    have hμ : P A < ⊤ := lt_of_le_of_lt
      (measure_mono (Set.subset_univ A)) (by simp)
    exact (integrableOn_const hμ.ne).integrable_indicator₀ hA
  have hfg : ∀ ω, f ω ≤ g ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simpa [g, Set.indicator, hω] using h_bound ω hω
    · rw [h_zero ω hω]
      simp [g, hω]
  have hInt := integral_mono hf hg hfg
  calc
    ∫ ω, f ω ∂P ≤ ∫ ω, g ω ∂P := hInt
    _ = B * (P A).toReal := by
      dsimp [g]
      rw [integral_indicator₀ hA, setIntegral_const]
      rw [smul_eq_mul, measureReal_def]
      ring

/-- The first-moment integrand is integrable as soon as its hitting/killing indicator
expression is a.e. measurable; the fragment factor itself is bounded by one. -/
theorem tagged_first_moment_integrable_of_aemeasurable
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (f : Ω → ℝ)
    (hf : AEMeasurable f P)
    (hEq : f = fun ω => if (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω) then
      taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) :
    Integrable f P := by
  apply integrable_of_aemeasurable_mem_unit_interval P f hf
  · intro ω
    rw [hEq]
    dsimp only
    by_cases h : (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)
    · simp [h]
      exact Real.rpow_nonneg
        (show 0 ≤ taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) from ENNReal.toReal_nonneg) ζ
    · simp [h]
  · intro ω
    rw [hEq]
    dsimp only
    by_cases h : (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)
    · simp [h]
      exact Real.rpow_le_one
        (show 0 ≤ taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) from ENNReal.toReal_nonneg)
        (taggedFragmentLength_le_one (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε)) hζ
    · simp [h]

/-- Increasing the fragment threshold increases the killed first-moment integrand pointwise. -/
theorem tagged_first_moment_integrand_mono_epsilon
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (ε₁ ε₂ : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : (ε₁ : ℝ) ≤ ε₂) :
    (if (taggedHittingTime e t ε₁ : EReal) < taggedKillingHeight e s t then
      taggedFragmentLength e t (taggedHittingTime e t ε₁) ^ ζ else 0) ≤
    (if (taggedHittingTime e t ε₂ : EReal) < taggedKillingHeight e s t then
      taggedFragmentLength e t (taggedHittingTime e t ε₂) ^ ζ else 0) := by
  by_cases h₁ : (taggedHittingTime e t ε₁ : EReal) < taggedKillingHeight e s t
  · have h₂ := taggedSurvival_mono_epsilon e s t ε₁ ε₂ hε h₁
    have htime := taggedHittingTime_mono_threshold e t hε
    have hlen : taggedFragmentLength e t (taggedHittingTime e t ε₁) ≤
        taggedFragmentLength e t (taggedHittingTime e t ε₂) :=
      taggedFragmentLength_antitone e t htime
    have hpow := Real.rpow_le_rpow
      (show 0 ≤ taggedFragmentLength e t (taggedHittingTime e t ε₁) from ENNReal.toReal_nonneg)
      hlen hζ
    simp [h₁, h₂, hpow]
  · by_cases h₂ : (taggedHittingTime e t ε₂ : EReal) < taggedKillingHeight e s t
    · have hnonneg : 0 ≤ taggedFragmentLength e t (taggedHittingTime e t ε₂) ^ ζ :=
        Real.rpow_nonneg ENNReal.toReal_nonneg ζ
      simp [h₁, h₂, hnonneg]
    · simp [h₁, h₂]

/-- On survival, the first-moment integrand is bounded by the threshold power. -/
theorem tagged_first_moment_integrand_le_threshold_power
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ))
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    (if (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t then
      taggedFragmentLength e t (taggedHittingTime e t ε) ^ ζ else 0) ≤
      (ε : ℝ) ^ ζ := by
  by_cases hSurvive : (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t
  · have hlen : taggedFragmentLength e t (taggedHittingTime e t ε) ≤ (ε : ℝ) :=
      FragmentCells.taggedFragmentLength_taggedHittingTime_le e t ε
    have hpow := Real.rpow_le_rpow
      (show 0 ≤ taggedFragmentLength e t (taggedHittingTime e t ε) from ENNReal.toReal_nonneg)
      hlen hζ
    simp [hSurvive, hpow]
  · have hpow : 0 ≤ (ε : ℝ) ^ ζ := Real.rpow_nonneg ε.2.le ζ
    simpa [hSurvive] using hpow

/-- The corresponding first-moment expectations are monotone in the threshold whenever
the two integrands are integrable. -/
theorem tagged_first_moment_integral_mono_epsilon
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (ε₁ ε₂ : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hε : (ε₁ : ℝ) ≤ ε₂)
    (h₁ : Integrable (fun ω => if (taggedHittingTime (e ω) (U ω) ε₁ : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε₁) ^ ζ else 0) P)
    (h₂ : Integrable (fun ω => if (taggedHittingTime (e ω) (U ω) ε₂ : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε₂) ^ ζ else 0) P) :
    (∫ ω, if (taggedHittingTime (e ω) (U ω) ε₁ : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε₁) ^ ζ else 0 ∂P) ≤
    ∫ ω, if (taggedHittingTime (e ω) (U ω) ε₂ : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε₂) ^ ζ else 0 ∂P := by
  apply integral_mono_ae h₁ h₂
  filter_upwards with ω
  exact tagged_first_moment_integrand_mono_epsilon
    (e ω) (s ω) (U ω) ε₁ ε₂ ζ hζ hε
/-- T120 identifies the tagged Lamperti path with the total marked-jump sum a.e. -/
theorem ae_taggedXi_marked_representation_of_gate
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      taggedLampertiXi (e ω) (U ω) u =
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ u : ℝ≥0∞) := by
  have h120out := h120 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  exact h120out.1

/-- Before the first killing atom, the tagged path equals the selected marked-jump sum. -/
theorem ae_taggedXi_eq_selected_before_killing_of_T120
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      (u : ℝ≥0∞) < markedFirstTime
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} →
      (taggedLampertiXi (e ω) (U ω) u).toReal =
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal := by
  have hXiMarked := ae_taggedXi_marked_representation_of_gate P p hp0 hp1 e s U
    he_meas he hs hes hU hUind h120
  filter_upwards [hXiMarked] with ω hXiMarked u hbefore
  exact taggedXi_toReal_eq_selected_before_firstTime (e ω) (U ω) u
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) (hXiMarked u) hbefore

/-- On survival, T119's fragment formula reads at the hitting height as the selected
Lamperti process evaluated at the corresponding clock time. -/
theorem tagged_survival_fragment_power_eq_selected_clock
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ))
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) (ζ : ℝ)
    (hSurvive : (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t)
    (hHit0 : 0 ≤ taggedHittingTime e t ε)
    (hHitEnd : taggedHittingTime e t ε < e t)
    (hFragment : ∀ h (hh : 0 ≤ h), h < e t →
      taggedFragmentLength e t h = Real.exp (-(taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩).toNNReal).toReal))
    (hXiMarked : ∀ u, taggedLampertiXi e t u =
      (markedJumpSum N Set.univ u : ℝ≥0∞))
    (hKill : ∀ h (hh : 0 ≤ h), h < e t →
      ((h : EReal) < taggedKillingHeight e s t ↔
        lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩ <
          markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})) :
    taggedFragmentLength e t (taggedHittingTime e t ε) ^ ζ =
      Real.exp (-ζ * (markedJumpSum N
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
          ⟨taggedHittingTime e t ε, hHit0⟩).toNNReal).toReal) := by
  let clockTime := lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
    ⟨taggedHittingTime e t ε, hHit0⟩
  have hσkill : clockTime < markedFirstTime N
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} :=
    (hKill (taggedHittingTime e t ε) hHit0 hHitEnd).mp hSurvive
  have hσfinite : clockTime ≠ ⊤ :=
    ne_of_lt (lt_of_lt_of_le hσkill le_top)
  have hσbefore : (clockTime.toNNReal : ℝ≥0∞) < markedFirstTime N
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
    rw [ENNReal.coe_toNNReal hσfinite]
    exact hσkill
  have hpower := tagged_hitting_fragment_power_eq_clock e t ε ζ hHit0 hHitEnd hFragment
  rw [hpower]
  have hselected := taggedXi_toReal_eq_selected_before_firstTime e t clockTime.toNNReal N
    (hXiMarked clockTime.toNNReal) hσbefore
  rw [hselected]
/-- T119 and T122 alone turn tagged survival into passage of the tagged Lamperti path. -/
theorem ae_taggedSurvival_implies_taggedXi_passage_of_gates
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
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) →
      firstPassageTime
        (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
        (-Real.log (ε : ℝ)) <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
  have hEU : IndepFun (fun ω t => e ω t) U P := by
    convert (hUind.comp measurable_id measurable_fst).symm using 1 <;>
      funext ω <;> rfl
  have h119out := h119 P e U he_meas he hU hEU
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hreg : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) :=
    ae_regular_uniform_tag_of_process_independence P e s U he_meas he hU hUind
  have hpos : ∀ᵐ ω ∂P, 0 < e ω (U ω) := by
    filter_upwards [h119out.1] with ω hfinite
    exact positive_tag_of_taggedLampertiXi_finite (e ω) (U ω) hfinite
  have hFragment : ∀ᵐ ω ∂P, ∀ h (hh0 : 0 < h), h < e ω (U ω) →
      taggedFragmentLength (e ω) (U ω) h = Real.exp (-(taggedLampertiXi (e ω) (U ω)
        (lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, le_of_lt hh0⟩).toNNReal).toReal) := by
    filter_upwards [h119out.2.2] with ω hω
    intro h hh0 hhEnd
    exact hω h hh0.le hhEnd |>.2
  have hClockFinite : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
        ⟨h, hh⟩ ≠ ⊤ := by
    filter_upwards [h119out.2.2] with ω hω
    intro h hh hhEnd
    exact (hω h hh hhEnd).1
  have hKill : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      ((h : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ↔
        lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩ < markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) := h122out.1
  filter_upwards [hreg, hpos, hFragment, hClockFinite, hKill]
    with ω hreg hpos hFragment hClockFinite hKill
  intro hSurvive
  exact taggedSurvival_implies_taggedXi_passage (e ω) (s ω) (U ω) ε _
    hSurvive hreg hpos hFragment hClockFinite hKill

/-- Adding T120 identifies the tagged passage with passage of the selected jump process. -/
theorem ae_taggedSurvival_implies_selectedPassage_of_gates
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
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) →
      firstPassageTime (fun u =>
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
        (-Real.log ε) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
  have hXiMarked := ae_taggedXi_marked_representation_of_gate P p hp0 hp1 e s U
    he_meas he hs hes hU hUind h120
  have hTaggedPass := ae_taggedSurvival_implies_taggedXi_passage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h122
  filter_upwards [hXiMarked, hTaggedPass] with ω hXiMarked hTaggedPass
  intro hSurvive
  apply taggedXi_passage_implies_selected_passage (e ω) (U ω)
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) (-Real.log ε)
  · exact hXiMarked
  · exact hTaggedPass hSurvive

/-- A selected first passage before killing implies tagged survival, using the
Lamperti area bound at the tagged endpoint. -/
theorem ae_selectedPassage_implies_taggedSurvival_of_gates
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
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      firstPassageTime (fun u =>
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
        (-Real.log ε) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} →
      (taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω) := by
  have hEU : IndepFun (fun ω t => e ω t) U P := by
    convert (hUind.comp measurable_id measurable_fst).symm using 1 <;>
      funext ω <;> rfl
  have h119out := h119 P e U he_meas he hU hEU
  have hXiMarked := ae_taggedXi_marked_representation_of_gate P p hp0 hp1 e s U
    he_meas he hs hes hU hUind h120
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hreg : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) :=
    ae_regular_uniform_tag_of_process_independence P e s U he_meas he hU hUind
  have hpos : ∀ᵐ ω ∂P, 0 < e ω (U ω) := by
    filter_upwards [h119out.1] with ω hfinite
    exact positive_tag_of_taggedLampertiXi_finite (e ω) (U ω) hfinite
  have hXiMono : ∀ᵐ ω ∂P,
      Monotone (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) := by
    filter_upwards [h119out.2.1.2.1] with ω hsub
    exact hsub.2.1
  have hFragment : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      taggedFragmentLength (e ω) (U ω) h = Real.exp (-(taggedLampertiXi (e ω) (U ω)
        (lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩).toNNReal).toReal) := by
    filter_upwards [h119out.2.2] with ω hω
    exact fun h hh hhEnd => (hω h hh hhEnd).2
  have hKill : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      ((h : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ↔
        lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩ < markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) := h122out.1
  filter_upwards [hreg, hpos, hXiMono, hXiMarked, hFragment, hKill]
    with ω hreg hpos hmono hXi hFragment hKill
  intro hPass
  exact selectedPassage_implies_taggedSurvival_of_area_bound
    (e ω) (s ω) (U ω) ε (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
    hPass hXi hpos.le hmono
    (fun u => taggedLampertiXi_toReal_nonneg (e ω) (U ω) u)
    hreg hpos
    (fun h hh0 hhEnd => hFragment h hh0.le hhEnd)
    (fun h hh hhEnd => hKill h hh hhEnd)

/-- T119, T120, and T122 identify tagged survival with selected-process passage
before the first killing jump, almost surely. -/
theorem ae_taggedSurvival_iff_selectedPassage_of_gates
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
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      (((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ↔
      firstPassageTime (fun u =>
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
        (-Real.log ε) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) := by
  have hForward := ae_taggedSurvival_implies_selectedPassage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122
  have hBackward := ae_selectedPassage_implies_taggedSurvival_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122
  filter_upwards [hForward, hBackward] with ω hForward hBackward
  exact ⟨hForward, hBackward⟩

/-- The gate-derived pathwise equivalence transfers the tagged survival probability
to the selected-process passage probability. -/
theorem taggedSurvival_measure_eq_selectedPassage_of_gates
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
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    P {ω | (taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)} =
    P {ω | firstPassageTime (fun u =>
      (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
      (-Real.log ε) <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} := by
  apply measure_congr
  filter_upwards [ae_taggedSurvival_iff_selectedPassage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122] with ω hω
  exact hω

/-- On survival, the tagged and selected first-passage times agree: both are before the
first killing jump, where T120 identifies their paths. -/
theorem ae_tagged_survival_selected_passage_time_eq_of_gates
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
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) →
      firstPassageTime (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          (-Real.log (ε : ℝ)) =
        firstPassageTime (fun u =>
          (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
          (-Real.log ε) := by
  have hEqBefore := ae_taggedXi_eq_selected_before_killing_of_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hUind h120
  have hTaggedPass := ae_taggedSurvival_implies_taggedXi_passage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h122
  have hSelectedPass := ae_taggedSurvival_implies_selectedPassage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122
  filter_upwards [hEqBefore, hTaggedPass, hSelectedPass] with
    ω hEqBefore hTaggedPass hSelectedPass
  intro hSurvive
  apply firstPassageTime_eq_of_eq_before_killing
    (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
    (fun u => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
    (-Real.log ε)
    (markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
  · intro u hu0 huK
    exact hEqBefore u huK
  · exact hTaggedPass hSurvive
  · exact hSelectedPass hSurvive

/-- Under T119, T120, and T122, the surviving fragment power is the selected process
evaluated at the Lamperti clock of its hitting height. -/
theorem ae_tagged_survival_fragment_power_eq_selected_clock_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) →
      taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ =
        Real.exp (-ζ * (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
          (lampertiTimeChange
            (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
            ⟨taggedHittingTime (e ω) (U ω) ε,
              taggedHittingTime_nonneg (e ω) (U ω) ε⟩).toNNReal).toReal) := by
  have hEU : IndepFun (fun ω t => e ω t) U P := by
    convert (hUind.comp measurable_id measurable_fst).symm using 1 <;>
      funext ω <;> rfl
  have h119out := h119 P e U he_meas he hU hEU
  have hXiMarked := ae_taggedXi_marked_representation_of_gate P p hp0 hp1 e s U
    he_meas he hs hes hU hUind h120
  have h122out := h122 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hreg : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) :=
    ae_regular_uniform_tag_of_process_independence P e s U he_meas he hU hUind
  have hpos : ∀ᵐ ω ∂P, 0 < e ω (U ω) := by
    filter_upwards [h119out.1] with ω hfinite
    exact positive_tag_of_taggedLampertiXi_finite (e ω) (U ω) hfinite
  have hHitEnd : ∀ᵐ ω ∂P, taggedHittingTime (e ω) (U ω) ε < e ω (U ω) := by
    filter_upwards [hreg, hpos] with ω hreg hpos
    exact_mod_cast taggedHittingTime_lt_endpoint_of_regular (e ω) (U ω) hreg hpos ε
  have hHit0 : ∀ ω, 0 ≤ taggedHittingTime (e ω) (U ω) ε := by
    exact fun ω => taggedHittingTime_nonneg (e ω) (U ω) ε
  have hFragment : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      taggedFragmentLength (e ω) (U ω) h = Real.exp (-(taggedLampertiXi (e ω) (U ω)
        (lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩).toNNReal).toReal) := by
    filter_upwards [h119out.2.2] with ω hω
    exact fun h hh hhEnd => (hω h hh hhEnd).2
  have hKill : ∀ᵐ ω ∂P, ∀ h (hh : 0 ≤ h), h < e ω (U ω) →
      ((h : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ↔
        lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩ < markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) := h122out.1
  filter_upwards [hXiMarked, hHitEnd, hFragment, hKill] with
    ω hXiMarked hHitEnd hFragment hKill
  intro hSurvive
  exact tagged_survival_fragment_power_eq_selected_clock
    (e ω) (s ω) (U ω) ε (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) ζ
    hSurvive (hHit0 ω) hHitEnd hFragment (fun u => hXiMarked u) hKill

/-- The killed first-moment integrand is the selected passage indicator times the
exponential of the selected process at the Lamperti inverse of the tagged hit height. -/
theorem ae_tagged_first_moment_integrand_eq_selected_clock_integrand_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h122 : GateStatements.taggedKilling_firstTime.{u}) :
    ∀ᵐ ω ∂P,
      (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) =
      if firstPassageTime (fun u =>
          (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
          (-Real.log ε) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} then
        Real.exp (-ζ * (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
          (lampertiTimeChange
            (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
            ⟨taggedHittingTime (e ω) (U ω) ε,
              taggedHittingTime_nonneg (e ω) (U ω) ε⟩).toNNReal).toReal) else 0 := by
  have hSurvival := ae_taggedSurvival_iff_selectedPassage_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε h119 h120 h122
  have hPower := ae_tagged_survival_fragment_power_eq_selected_clock_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε ζ h119 h120 h122
  filter_upwards [hSurvival, hPower] with ω hSurvival hPower
  by_cases htagged : (taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)
  · have hselected := hSurvival.mp htagged
    rw [ite_eq_left htagged, ite_eq_left hselected]
    exact hPower htagged
  · have hselected : ¬ firstPassageTime (fun u =>
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
        (-Real.log ε) <
        markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
      intro h
      exact htagged (hSurvival.mpr h)
    rw [ite_eq_right htagged, ite_eq_right hselected]

/-- A strict crossing cannot occur before the Lamperti clock of the tagged threshold.
The area at an earlier time is strictly below the infimum defining the threshold height. -/
theorem tagged_hitting_clock_no_crossing_before
    (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ))
    (hHit0 : 0 ≤ taggedHittingTime e t ε)
    (hHitEnd : taggedHittingTime e t ε < e t)
    (hξmono : Monotone (fun u => (taggedLampertiXi e t u).toReal))
    (hξnonneg : ∀ u, 0 ≤ (taggedLampertiXi e t u).toReal)
    (hFragment : ∀ h (hh : 0 ≤ h), h < e t →
      taggedFragmentLength e t h = Real.exp (-(taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩).toNNReal).toReal)) :
    let τ := lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
      ⟨taggedHittingTime e t ε, hHit0⟩
    ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < τ →
      (taggedLampertiXi e t u).toReal ≤ -Real.log (ε : ℝ) := by
  dsimp only
  intro u hu0 huτ
  let τ := lampertiTimeChange (fun v => (taggedLampertiXi e t v).toReal)
    ⟨taggedHittingTime e t ε, hHit0⟩
  let ξ : ℝ≥0 → ℝ := fun v => (taggedLampertiXi e t v).toReal
  let A : ℝ≥0∞ := ∫⁻ r in Set.Ioc (0 : ℝ) u,
    ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))
  have hAtop : A ≠ ⊤ := by
    dsimp [A]
    exact ne_of_lt (lt_of_le_of_lt (lampertiArea_le_time ξ u hξnonneg)
      ENNReal.ofReal_lt_top)
  have hAle : A ≤ ENNReal.ofReal (taggedHittingTime e t ε) := by
    by_contra hnot
    have hcross : ENNReal.ofReal (taggedHittingTime e t ε) < A := lt_of_not_ge hnot
    have hclock := lampertiTimeChange_le_of_area_gt ξ
      ⟨taggedHittingTime e t ε, hHit0⟩ u hu0 hcross
    exact (not_lt_of_ge hclock) huτ
  have hAreal : A.toReal ≤ taggedHittingTime e t ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAle
    simpa [ENNReal.toReal_ofReal hHit0] using h
  have hAend : A.toReal < e t := lt_of_le_of_lt hAreal hHitEnd
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hApos : 0 < A.toReal := by
    apply ENNReal.toReal_pos
    · exact (lampertiArea_pos_of_monotone ξ u hu0 hξmono hξnonneg).ne'
    · exact hAtop
  have hclockA : lampertiTimeChange ξ ⟨A.toReal, hA0⟩ = (u : ℝ≥0∞) := by
    exact lampertiTimeChange_area_toReal_eq ξ u hξmono hξnonneg
  have hAne : A.toReal ≠ taggedHittingTime e t ε := by
    intro heq
    have hclockHit : lampertiTimeChange ξ
        ⟨taggedHittingTime e t ε, hHit0⟩ = (u : ℝ≥0∞) := by
      simpa [heq] using hclockA
    rw [hclockHit] at huτ
    exact (lt_irrefl _) huτ
  have hAstr : A.toReal < taggedHittingTime e t ε := lt_of_le_of_ne hAreal hAne
  by_contra hcrossNot
  have hcross := lt_of_not_ge hcrossNot
  have hclockFrag := hFragment A.toReal hA0 hAend
  have hFrag : taggedFragmentLength e t A.toReal = Real.exp (-(ξ u)) := by
    simpa [ξ, hclockA] using hclockFrag
  have hsmall : taggedFragmentLength e t A.toReal < (ε : ℝ) := by
    rw [hFrag]
    exact (exp_neg_lt_iff_neg_log_lt ε.2).2 hcross
  have hHitLe : taggedHittingTime e t ε ≤ A.toReal := by
    unfold taggedHittingTime
    apply csInf_le (taggedHittingTime_set_nonempty e t ε).2
    exact ⟨hApos, hsmall⟩
  exact (not_lt_of_ge hHitLe) hAstr

/-- If there is no strict crossing before `τ`, then the infimum first-passage time is
at least `τ`. -/
theorem firstPassageTime_ge_of_no_crossing_before
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (τ : ℝ≥0∞)
    (hNoCross : ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < τ → ξ u ≤ x) :
    τ ≤ firstPassageTime ξ x := by
  by_contra hnot
  have hlt : firstPassageTime ξ x < τ := lt_of_not_ge hnot
  obtain ⟨u, hu0, hux, huτ⟩ :=
    (firstPassageTime_lt_iff_exists_crossing ξ x τ).mp hlt
  exact (not_lt_of_ge (hNoCross u hu0 huτ)) hux

/-- The tagged hit-height clock is no later than strict first passage of its Lamperti
path. -/
theorem tagged_hitting_clock_le_firstPassageTime
    (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ))
    (hHit0 : 0 ≤ taggedHittingTime e t ε)
    (hHitEnd : taggedHittingTime e t ε < e t)
    (hξmono : Monotone (fun u => (taggedLampertiXi e t u).toReal))
    (hξnonneg : ∀ u, 0 ≤ (taggedLampertiXi e t u).toReal)
    (hFragment : ∀ h (hh : 0 ≤ h), h < e t →
      taggedFragmentLength e t h = Real.exp (-(taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩).toNNReal).toReal)) :
    lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
      ⟨taggedHittingTime e t ε, hHit0⟩ ≤
    firstPassageTime (fun u => (taggedLampertiXi e t u).toReal) (-Real.log (ε : ℝ)) := by
  exact firstPassageTime_ge_of_no_crossing_before
    (fun u => (taggedLampertiXi e t u).toReal) (-Real.log (ε : ℝ))
    (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
      ⟨taggedHittingTime e t ε, hHit0⟩)
    (tagged_hitting_clock_no_crossing_before e t ε hHit0 hHitEnd
      hξmono hξnonneg hFragment)

/-- A strict crossing at a positive time bounds the infimum first-passage time from above. -/
theorem firstPassageTime_le_of_strict_crossing
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (τ : ℝ≥0∞)
    (hτfinite : τ ≠ ⊤) (hτ : 0 < τ) (hcross : x < ξ τ.toNNReal) :
    firstPassageTime ξ x ≤ τ := by
  have hτcoerce : (τ.toNNReal : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτfinite
  unfold firstPassageTime
  calc
    (⨅ t, ⨅ (_ : 0 < t ∧ x < ξ t), (t : ℝ≥0∞)) ≤ (τ.toNNReal : ℝ≥0∞) :=
      iInf₂_le τ.toNNReal ⟨ENNReal.toNNReal_pos (ne_of_gt hτ) hτfinite, hcross⟩
    _ = τ := hτcoerce
/-- For a nonnegative exponent, the tagged fragment power dominates the exponential of
the Lamperti process at its finite first-passage time. -/
theorem tagged_hitting_fragment_power_ge_firstPassage_exponential
    (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hHit0 : 0 ≤ taggedHittingTime e t ε)
    (hHitEnd : taggedHittingTime e t ε < e t)
    (hξmono : Monotone (fun u => (taggedLampertiXi e t u).toReal))
    (hξnonneg : ∀ u, 0 ≤ (taggedLampertiXi e t u).toReal)
    (hFragment : ∀ h (hh : 0 ≤ h), h < e t →
      taggedFragmentLength e t h = Real.exp (-(taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩).toNNReal).toReal))
    (hTfinite : firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
      (-Real.log (ε : ℝ)) ≠ ⊤) :
    Real.exp (-ζ * (taggedLampertiXi e t
      (firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
        (-Real.log (ε : ℝ))).toNNReal).toReal) ≤
      taggedFragmentLength e t (taggedHittingTime e t ε) ^ ζ := by
  have hclockle := tagged_hitting_clock_le_firstPassageTime e t ε hHit0 hHitEnd
    hξmono hξnonneg hFragment
  let τ := lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
    ⟨taggedHittingTime e t ε, hHit0⟩
  let T := firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
    (-Real.log (ε : ℝ))
  have hTtop : T < ⊤ := lt_top_iff_ne_top.mpr hTfinite
  have hτfinite : τ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hclockle hTtop)
  have hτT : τ.toNNReal ≤ T.toNNReal := ENNReal.toNNReal_mono hTfinite hclockle
  have hξle : (taggedLampertiXi e t τ.toNNReal).toReal ≤
      (taggedLampertiXi e t T.toNNReal).toReal := hξmono hτT
  have hclockPower := tagged_hitting_fragment_power_eq_clock e t ε ζ hHit0 hHitEnd hFragment
  rw [hclockPower]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hξle hζ
  dsimp [τ, T] at hmul ⊢
  linarith

end LISPowerLaw.Proofs.KillingEstimates

end
