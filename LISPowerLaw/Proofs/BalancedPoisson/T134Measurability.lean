module

public import LISPowerLaw.Proofs.BalancedPoisson.T134Passage
public import LISPowerLaw.Proofs.GateStatements.INT

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- A measurable representative of first passage obtained from rational
observation times. -/
noncomputable def rationalFirstPassageTime (ξ : ℝ≥0 → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ x < ξ (q : ℝ).toNNReal then
    ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
/-- Monotonicity lets us replace the continuum of strict crossing times by
rational observation times. -/
theorem firstPassageTime_eq_ratInf_of_monotone
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (hξ : Monotone ξ) :
    firstPassageTime ξ x = rationalFirstPassageTime ξ x := by
  let A : ℚ → ℝ≥0∞ := fun q =>
    if 0 < q ∧ x < ξ (q : ℝ).toNNReal then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
  change firstPassageTime ξ x = ⨅ q, A q
  apply le_antisymm
  · unfold firstPassageTime
    apply le_iInf
    intro q
    by_cases hcond : 0 < q ∧ x < ξ (q : ℝ).toNNReal
    · have hqpos : 0 < (q : ℝ).toNNReal :=
        Real.toNNReal_pos.mpr (by exact_mod_cast hcond.1)
      have hmem : (q : ℝ).toNNReal ∈ {t : ℝ≥0 | 0 < t ∧ x < ξ t} :=
        ⟨hqpos, hcond.2⟩
      calc
        (⨅ s, ⨅ (_ : 0 < s ∧ x < ξ s), (s : ℝ≥0∞)) ≤
            (q : ℝ).toNNReal := iInf₂_le _ hmem
        _ = A q := by simp [A, hcond]
    · simp [A, hcond]
  · unfold firstPassageTime
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    have hYle : (⨅ q : ℚ, A q) ≤ (s : ℝ≥0∞) := by
      by_contra hnot
      have hsY : (s : ℝ≥0∞) < ⨅ q : ℚ, A q := lt_of_not_ge hnot
      by_cases htop : (⨅ q : ℚ, A q) = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt (s : ℝ)
        have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs.1
        have hqR : (0 : ℝ) < q := lt_trans hsR hq
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
        have hqpos : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.mpr hqR
        have hsqR : (s : ℝ) < ((q : ℝ).toNNReal : ℝ) := by
          rw [Real.coe_toNNReal (q : ℝ) (le_of_lt hqR)]
          exact hq
        have hsq : s < (q : ℝ).toNNReal := NNReal.coe_lt_coe.mpr hsqR
        have hqcross : x < ξ (q : ℝ).toNNReal :=
          lt_of_lt_of_le hs.2 (hξ hsq.le)
        have hAq : A q = ((q : ℝ).toNNReal : ℝ≥0∞) := by
          simp [A, hqQ, hqcross]
        have hle := iInf_le (fun q : ℚ => A q) q
        rw [htop, hAq] at hle
        simp at hle
      · have hsY' : s < (⨅ q : ℚ, A q).toNNReal := by
          have hcoe := ENNReal.coe_toNNReal htop
          exact ENNReal.coe_lt_coe.mp (by rw [hcoe]; exact hsY)
        obtain ⟨q, hq0, hsq, hqY⟩ :=
          NNReal.lt_iff_exists_rat_btwn s (⨅ q : ℚ, A q).toNNReal |>.mp hsY'
        have hqpos : 0 < (q : ℝ).toNNReal := lt_trans hs.1 hsq
        have hqR : (0 : ℝ) < q := Real.toNNReal_pos.mp hqpos
        have hqcross : x < ξ (q : ℝ).toNNReal :=
          lt_of_lt_of_le hs.2 (hξ (le_of_lt hsq))
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
        have hAq : A q = ((q : ℝ).toNNReal : ℝ≥0∞) := by
          simp [A, hqQ, hqcross]
        have hle := iInf_le (fun q : ℚ => A q) q
        have hqYLt : A q < ⨅ q : ℚ, A q := by
          rw [hAq]
          have hcoe := ENNReal.coe_toNNReal htop
          calc
            ((q : ℝ).toNNReal : ℝ≥0∞) <
                ((⨅ q : ℚ, A q).toNNReal : ℝ≥0∞) :=
              ENNReal.coe_lt_coe.mpr hqY
            _ = ⨅ q : ℚ, A q := hcoe
        exact (not_lt_of_ge hle) hqYLt
    exact hYle

/-- A.e. monotonicity and a.e. measurability at each fixed time imply a.e.
measurability of the random first-passage time. -/
theorem aemeasurable_firstPassageTime
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t => ξ t ω))
    (hξ : ∀ t, AEMeasurable (fun ω => ξ t ω) P) :
    AEMeasurable (fun ω => firstPassageTime (fun t => ξ t ω) x) P := by
  let A : ℚ → Ω → ℝ≥0∞ := fun q ω =>
    if 0 < q ∧ x < ξ (q : ℝ).toNNReal ω then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
  have hA : ∀ q : ℚ, AEMeasurable (A q) P := by
    intro q
    have hmeas : Measurable (fun y : ℝ =>
        if 0 < q ∧ x < y then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) := by
      by_cases hq : 0 < q
      · simpa [hq] using (Measurable.ite
          (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
      · simp [hq]
    exact hmeas.comp_aemeasurable (hξ (q : ℝ).toNNReal)
  have hY : AEMeasurable (fun ω => ⨅ q : ℚ, A q ω) P := AEMeasurable.iInf hA
  have hEq : (fun ω => firstPassageTime (fun t => ξ t ω) x) =ᵐ[P]
      (fun ω => ⨅ q : ℚ, A q ω) := by
    filter_upwards [hmono] with ω hω
    simpa [A, rationalFirstPassageTime] using
      firstPassageTime_eq_ratInf_of_monotone (fun t => ξ t ω) x hω
  exact hY.congr hEq.symm

/-- The T119 subordinator output supplies the fixed-time measurability and
path monotonicity needed for first-passage measurability. -/
theorem aemeasurable_taggedLampertiFirstPassageTime_of_T119
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h119 : GateStatements.prop2_3_law_tagged.{u}) (x : ℝ) :
    AEMeasurable (fun ω => firstPassageTime
      (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) x) P := by
  let ξ : ℝ≥0 → Ω → ℝ := fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal
  have hsub : IsSubordinatorWithLevyMeasure ξ P levyMeasureTagged :=
    (h119 P e U he_meas he hU hU_ind).2.1
  apply aemeasurable_firstPassageTime P ξ x
  · exact hsub.2.1.mono fun ω hω => hω.2.1
  · intro t
    have hLaw := hsub.2.2.1 0 t
    have hdiff : AEMeasurable (fun ω => ξ (0 + t) ω - ξ 0 ω) P := hLaw.aemeasurable
    have hEq : (fun ω => ξ (0 + t) ω - ξ 0 ω) =ᵐ[P] fun ω => ξ t ω := by
      filter_upwards [hsub.2.1] with ω hω
      simp [hω.1]
    exact hdiff.congr hEq

/-- A subordinator with a strictly positive Laplace exponent crosses every
fixed finite level almost surely. -/
theorem ae_firstPassageTime_ne_top_of_positiveLaplaceExponent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ))) (a : ℝ)
    (hsub : IsSubordinatorWithLevyMeasure ξ P ν)
    (hψ : 0 < ∫ x, 1 - Real.exp (-(x : ℝ)) ∂ν) :
    ∀ᵐ ω ∂P, firstPassageTime (fun t => ξ t ω) a ≠ ⊤ := by
  let ψ : ℝ := ∫ x, 1 - Real.exp (-(x : ℝ)) ∂ν
  let S : Ω → ℝ≥0∞ := fun ω => firstPassageTime (fun t => ξ t ω) a
  have hbound (n : ℕ) : P {ω | S ω = ⊤} ≤
      ENNReal.ofReal (Real.exp (a - ((n + 1 : ℕ) : ℝ) * ψ)) := by
    let t : ℝ≥0 := n + 1
    let Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(ξ t ω)))
    have hLaw : HasLaw (fun ω => ξ (0 + t) ω - ξ 0 ω) (P.map (ξ t)) P :=
      hsub.2.2.1 0 t
    have hXt0 : AEMeasurable (fun ω => ξ (0 + t) ω - ξ 0 ω) P :=
      hLaw.aemeasurable
    have hXt : AEMeasurable (fun ω => ξ t ω) P := by
      apply hXt0.congr
      filter_upwards [hsub.2.1] with ω hω
      simp [hω.1]
    have hY : AEMeasurable Y P := by
      have hfun : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-y))) := by
        fun_prop
      exact hfun.comp_aemeasurable hXt
    have hLap := hsub.2.2.2.2 t 1 (by norm_num)
    have hYint : ∫⁻ ω, Y ω ∂P =
        ENNReal.ofReal (Real.exp (-(t : ℝ) * ψ)) := by
      calc
        _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-1 * ξ t ω)) ∂P := by
          congr 1
          funext ω
          simp [Y]
        _ = ENNReal.ofReal (∫ ω, Real.exp (-1 * ξ t ω) ∂P) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hLap.1
            (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
        _ = ENNReal.ofReal (Real.exp (-(t : ℝ) * ψ)) := by
          rw [hLap.2.2]
          congr 2
          simp [ψ]
    have hthreshold : ENNReal.ofReal (Real.exp (-a)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hthresholdTop : ENNReal.ofReal (Real.exp (-a)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hmark := meas_ge_le_lintegral_div hY hthreshold hthresholdTop
    have hsubset : {ω | S ω = ⊤} ⊆
        {ω | ENNReal.ofReal (Real.exp (-a)) ≤ Y ω} := by
      intro ω hω
      have hnotcross : ¬ a < ξ t ω := by
        intro hcross
        have hpass : S ω ≤ (t : ℝ≥0∞) := by
          exact firstPassageTime_le_of_above (fun v => ξ v ω) a (by positivity) hcross
        change firstPassageTime (fun v => ξ v ω) a ≤ (t : ℝ≥0∞) at hpass
        change firstPassageTime (fun v => ξ v ω) a = ⊤ at hω
        rw [hω] at hpass
        simp at hpass
      have hreal : Real.exp (-a) ≤ Real.exp (-(ξ t ω)) :=
        Real.exp_le_exp.mpr (neg_le_neg (le_of_not_gt hnotcross))
      exact ENNReal.ofReal_le_ofReal hreal
    calc
      P {ω | S ω = ⊤} ≤ P {ω | ENNReal.ofReal (Real.exp (-a)) ≤ Y ω} :=
        measure_mono hsubset
      _ ≤ (∫⁻ ω, Y ω ∂P) / ENNReal.ofReal (Real.exp (-a)) := hmark
      _ = ENNReal.ofReal (Real.exp (a - (t : ℝ) * ψ)) := by
        rw [hYint, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
        rw [← Real.exp_sub]
        congr 1
        ring_nf
      _ = ENNReal.ofReal (Real.exp (a - ((n + 1 : ℕ) : ℝ) * ψ)) := by
        congr 2
        simp [t]
  have harg : Tendsto (fun n : ℕ => a - ((n + 1 : ℕ) : ℝ) * ψ)
      atTop atBot := by
    have hnat : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ => (-ψ) * ((n : ℝ) + 1)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_iff_pos.mpr hψ)).2 hnat
    have hconst : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have hsum := hconst.add_atBot hmul
    simpa [sub_eq_add_neg, mul_comm, Nat.cast_add] using hsum
  have hexp : Tendsto
      (fun n : ℕ => ENNReal.ofReal (Real.exp (a - ((n + 1 : ℕ) : ℝ) * ψ)))
      atTop (𝓝 0) := by
    have hreal := Real.tendsto_exp_atBot.comp harg
    simpa [Function.comp_def, Nat.cast_add] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hzero : P {ω | S ω = ⊤} = 0 := by
    by_contra hne
    have hpos : 0 < P {ω | S ω = ⊤} := pos_iff_ne_zero.mpr hne
    have hevent : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (Real.exp (a - ((n + 1 : ℕ) : ℝ) * ψ)) <
          P {ω | S ω = ⊤} := (tendsto_order.1 hexp).2 _ hpos
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    exact (not_lt_of_ge (hbound N)) (hN N le_rfl)
  simpa only [ae_iff, not_not] using hzero

/-- The tagged Lévy measure gives a positive Laplace exponent, since its mass
on a balanced band is positive and the integrand is positive at every jump. -/
theorem taggedLevy_laplaceExponent_pos_of_band
    (hfi : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-(x : ℝ))) levyMeasureTagged) :
    0 < ∫ x, 1 - Real.exp (-(x : ℝ)) ∂levyMeasureTagged := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(x : ℝ))
  let r : Set.Ioo (1 / 2 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  have hnonneg : ∀ x, 0 ≤ f x := by
    intro x
    dsimp [f]
    have hexp : Real.exp (-(x : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr x.2)
    linarith
  have hfi' : Integrable f levyMeasureTagged := by simpa [f] using hfi
  have hBpos : 0 < levyMeasureTagged B := by
    simpa [B, r] using levyMeasureTagged_band_pos r
  have hsubset : B ⊆ Function.support f := by
    intro x _hx
    simp only [Function.mem_support]
    have hfx : 0 < f x := by
      dsimp [f]
      have hexp : Real.exp (-(x : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr x.2)
      linarith
    exact hfx.ne'
  have hsupport : 0 < levyMeasureTagged (Function.support f) :=
    lt_of_lt_of_le hBpos (measure_mono hsubset)
  simpa [f] using (integral_pos_iff_support_of_nonneg hnonneg hfi').2 hsupport

/-- T119's tagged Lamperti process crosses every fixed finite logarithmic
level almost surely. -/
theorem ae_taggedLampertiFirstPassage_ne_top_of_T119
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h119 : GateStatements.prop2_3_law_tagged.{u}) (x : ℝ) :
    ∀ᵐ ω ∂P, firstPassageTime
      (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) x ≠ ⊤ := by
  let ξ : ℝ≥0 → Ω → ℝ := fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal
  have hsub : IsSubordinatorWithLevyMeasure ξ P levyMeasureTagged :=
    (h119 P e U he_meas he hU hU_ind).2.1
  have hfi := hsub.2.2.2.2 1 1 (by norm_num)
  have hfi' : Integrable (fun y : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-(y : ℝ))) levyMeasureTagged := by
    simpa [neg_one_mul] using hfi.2.1
  exact ae_firstPassageTime_ne_top_of_positiveLaplaceExponent
    P ξ levyMeasureTagged x hsub (taggedLevy_laplaceExponent_pos_of_band hfi')

/-- On the same T119 probability-one set, a finite Lamperti first passage
reaches its target level. -/
theorem ae_taggedLampertiFirstPassage_level_le_of_T119
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h119 : GateStatements.prop2_3_law_tagged.{u}) (x : ℝ) :
    ∀ᵐ ω ∂P,
      firstPassageTime
          (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) x ≠ ⊤ ∧
        x ≤ (taggedLampertiXi (e ω) (U ω)
          (firstPassageTime
            (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) x).toNNReal).toReal := by
  let ξ : ℝ≥0 → Ω → ℝ := fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal
  have hsub : IsSubordinatorWithLevyMeasure ξ P levyMeasureTagged :=
    (h119 P e U he_meas he hU hU_ind).2.1
  have hfinite := ae_taggedLampertiFirstPassage_ne_top_of_T119
    P e U he_meas he hU hU_ind h119 x
  filter_upwards [hfinite, hsub.2.1] with ω hfinite hpath
  rcases hpath with ⟨_hzero, hmono, hright⟩
  refine ⟨hfinite, ?_⟩
  exact firstPassageTime_level_le_of_monotone_rightContinuous
    (fun t => ξ t ω) x hmono hright rfl hfinite

/-- Select a measurable version of the T119 first-passage time while retaining
its almost-sure finiteness and level-attainment properties. -/
theorem exists_measurable_taggedLampertiFirstPassage_with_level_of_T119
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h119 : GateStatements.prop2_3_law_tagged.{u}) (x : ℝ) :
    ∃ S : Ω → ℝ≥0∞, Measurable S ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ ∧
        x ≤ (taggedLampertiXi (e ω) (U ω) (S ω).toNNReal).toReal) ∧
      S =ᵐ[P] (fun ω => firstPassageTime
        (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) x) := by
  have hgood := ae_taggedLampertiFirstPassage_level_le_of_T119
    P e U he_meas he hU hU_ind h119 x
  obtain ⟨S, hS, hEq⟩ := aemeasurable_taggedLampertiFirstPassageTime_of_T119
    P e U he_meas he hU hU_ind h119 x
  refine ⟨S, hS, ?_, hEq.symm⟩
  filter_upwards [hgood, hEq.symm] with ω hω hωEq
  have hEq' : S ω = firstPassageTime
      (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) x := hωEq
  rw [hEq']
  exact hω

end LISPowerLaw.Proofs.BalancedPoisson

end
