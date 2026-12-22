module

public import LISPowerLaw.Proofs.ExcursionRegularity.VervaatTransfer

/-! Bridge and Vervaat transfer lemmas for the excursion no-equal-split property. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open LISPowerLaw.Proofs.BridgeLaw LISPowerLaw.Proofs.Regularity
open WithLp
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

/-- Brownian bridges almost surely satisfy the two-sided rational interval split condition. -/
theorem ae_bridgePath_no_equal_split_at_rationalIntervalArgminWithBelowSides
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides
        (LISPowerLaw.bridgePath W hcont ω) := by
  have hprops := ae_bridgePath_strictDistinctInteriorLocalMinima hW hcont
  have hsplit := ae_bridgePath_no_equal_split_at_minima hW hcont hprops
  filter_upwards [hsplit] with ω hsplitω
  intro u p q v
  by_cases hv : 0 ≤ u ∧ u < p ∧ 0 < p ∧ p < q ∧ q < v ∧ v ≤ 1
  · let x : I := excursionRationalUnitPoint u (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact hu0) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hup.le (le_trans hpq.le (le_trans hqv.le hv1)))
    let a : I := excursionRationalUnitPoint p (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_of_lt hp0) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hpq.le (le_trans hqv.le hv1))
    let b : I := excursionRationalUnitPoint q (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hp0.le hpq.le) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hqv.le hv1)
    let y : I := excursionRationalUnitPoint v (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hp0.le (le_trans hpq.le hqv.le)) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact hv1)
    let f := LISPowerLaw.bridgePath W hcont ω
    let m := affineIntervalFirstArgmin f a b
    by_cases hm : a < m ∧ m < b ∧ f x < f m ∧ f y < f m
    · have hab : a < b := by
        apply Subtype.coe_lt_coe.mpr
        simpa [a, b, excursionRationalUnitPoint] using
          (show (p : ℝ) < q by exact_mod_cast hv.2.2.2.1)
      have ha0 : (0 : ℝ) < (a : ℝ) := by
        simpa [a, excursionRationalUnitPoint] using
          (show (0 : ℝ) < p by exact_mod_cast hv.2.2.1)
      have hb1 : (b : ℝ) < 1 := by
        simpa [b, excursionRationalUnitPoint] using
          (show (q : ℝ) < 1 by exact_mod_cast lt_of_lt_of_le hv.2.2.2.2.1 hv.2.2.2.2.2)
      have hloc : IsLocalMin (fun t : I => f t) m :=
        affineIntervalFirstArgmin_isLocalMin hab rfl hm.1 hm.2.1
      have hxa : x < a := by
        apply Subtype.coe_lt_coe.mpr
        simpa [x, a, excursionRationalUnitPoint] using
          (show (u : ℝ) < p by exact_mod_cast hv.2.1)
      have hby : b < y := by
        apply Subtype.coe_lt_coe.mpr
        simpa [b, y, excursionRationalUnitPoint] using
          (show (q : ℝ) < v by exact_mod_cast hv.2.2.2.2.1)
      have hleft : ({t : I | t ≤ m ∧ f t < f m}).Nonempty :=
        ⟨x, le_trans hxa.le hm.1.le, hm.2.2.1⟩
      have hright : ({t : I | m ≤ t ∧ f t < f m}).Nonempty :=
        ⟨y, le_trans hm.2.1.le hby.le, hm.2.2.2⟩
      have hneq := hsplitω m
        (lt_trans ha0 (by exact_mod_cast hm.1))
        (lt_trans (by exact_mod_cast hm.2.1) hb1)
        hloc hleft hright
      have hUnequalM : (m : ℝ) - rationalExcursionLeftBoundary f m ≠
          rationalExcursionRightBoundary f m - (m : ℝ) := by
        intro heq
        apply hneq
        rw [← rationalExcursionLeftBoundary_eq f m,
          ← rationalExcursionRightBoundary_eq f m]
        exact heq
      have hUnequal : (rationalIntervalSplitDurations f a b).1 ≠
          (rationalIntervalSplitDurations f a b).2 := by
        simpa [rationalIntervalSplitDurations, m] using hUnequalM
      unfold rationalIntervalArgminSplitUnequalWithBelowSides
      rw [dite_eq_left hv]
      change (if hc : a < m ∧ m < b ∧ f x < f m ∧ f y < f m then
          (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2 else True)
      rw [dite_eq_left hm]
      exact hUnequal
    · unfold rationalIntervalArgminSplitUnequalWithBelowSides
      rw [dite_eq_left hv]
      change (if hc : a < m ∧ m < b ∧ f x < f m ∧ f y < f m then
          (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2 else True)
      rw [dite_eq_right hm]
      exact True.intro
  · simp [rationalIntervalArgminSplitUnequalWithBelowSides, hv]

/-- The bridge split estimate proves the measurable endpoint-drop interval event. -/
theorem ae_bridgePath_no_equal_split_at_drop_rationalIntervalArgmin {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop
        (LISPowerLaw.bridgePath W hcont ω) := by
  have hprops : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima
        (LISPowerLaw.bridgePath W hcont ω) := by
    filter_upwards [ae_brownianBridge_distinct_local_min_values hW hcont] with ω hω
    exact hasStrictDistinctInteriorLocalMinima_of_distinctValues
      (bridgePath W hcont ω) hω
  have hsplit := ae_bridgePath_no_equal_split_at_drop_minima_add_const
    hW hcont (fun _ => 0) (by simpa using hprops)
  filter_upwards [hprops, hsplit,
    LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
    with ω hpropsω hsplitω hend
  intro p q
  by_cases hv : 0 < p ∧ p < q ∧ q < 1
  · let a : I := excursionRationalUnitPoint p (by exact_mod_cast hv.1.le)
      (by exact_mod_cast (le_trans hv.2.1.le hv.2.2.le))
    let b : I := excursionRationalUnitPoint q
      (by exact_mod_cast (le_trans hv.1.le hv.2.1.le))
      (by exact_mod_cast hv.2.2.le)
    let m := affineIntervalFirstArgmin (bridgePath W hcont ω) a b
    by_cases hm : a < m ∧ m < b ∧ (bridgePath W hcont ω) 1 <
        (bridgePath W hcont ω) m
    · have hab : a < b := by
        apply Subtype.coe_lt_coe.mpr
        simpa [a, b, excursionRationalUnitPoint] using
          (show (p : ℝ) < q by exact_mod_cast hv.2.1)
      have hloc : IsLocalMin (fun t : I => bridgePath W hcont ω t) m := by
        exact affineIntervalFirstArgmin_isLocalMin hab rfl hm.1 hm.2.1
      have hloc' : IsLocalMin
          (fun t : I => (bridgePath W hcont ω + ContinuousMap.const I (0 : ℝ)) t) m :=
        (isLocalMin_add_const_iff (bridgePath W hcont ω) 0 m).mpr hloc
      have hleft : ({t : I | t ≤ m ∧ bridgePath W hcont ω t <
          bridgePath W hcont ω m}).Nonempty := by
        refine ⟨0, ?_, ?_⟩
        · exact bot_le
        · rw [hend]
          exact hm.2.2
      have hright : ({t : I | m ≤ t ∧ bridgePath W hcont ω t <
          bridgePath W hcont ω m}).Nonempty := by
        refine ⟨1, ?_, ?_⟩
        · exact le_top
        · exact hm.2.2
      have hleft' : ({t : I | t ≤ m ∧
          (bridgePath W hcont ω + ContinuousMap.const I (0 : ℝ)) t <
            (bridgePath W hcont ω + ContinuousMap.const I (0 : ℝ)) m}).Nonempty := by
        simpa using hleft
      have hright' : ({t : I | m ≤ t ∧
          (bridgePath W hcont ω + ContinuousMap.const I (0 : ℝ)) t <
            (bridgePath W hcont ω + ContinuousMap.const I (0 : ℝ)) m}).Nonempty := by
        simpa using hright
      have h0a : (0 : ℝ) < (a : ℝ) := by
        simp [a, excursionRationalUnitPoint]
        exact_mod_cast hv.1
      have hb1 : (b : ℝ) < 1 := by
        simp [b, excursionRationalUnitPoint]
        exact_mod_cast hv.2.2
      have hneq := hsplitω m
        (lt_trans h0a (by exact_mod_cast hm.1))
        (lt_trans (by exact_mod_cast hm.2.1) hb1) hloc' hleft' hright'
        (by simpa using hm.2.2)
      have hneq0 := hneq
      rw [excursionLeftBoundary_add_const, excursionRightBoundary_add_const] at hneq0
      have hUnequalM : (m : ℝ) - rationalExcursionLeftBoundary
          (bridgePath W hcont ω) m ≠ rationalExcursionRightBoundary
          (bridgePath W hcont ω) m - (m : ℝ) := by
        intro heq
        apply hneq0
        rw [← rationalExcursionLeftBoundary_eq, ← rationalExcursionRightBoundary_eq]
        exact heq
      have hUnequal : (rationalIntervalSplitDurations
          (bridgePath W hcont ω) a b).1 ≠
          (rationalIntervalSplitDurations (bridgePath W hcont ω) a b).2 := by
        simpa [rationalIntervalSplitDurations, m] using hUnequalM
      simp [rationalIntervalArgminDropSplitUnequal, hv, a, b, m, hm, hUnequal]
    · simp [rationalIntervalArgminDropSplitUnequal, hv, a, b, m, hm]
  · simp [rationalIntervalArgminDropSplitUnequal, hv]

/-- The measurable endpoint-drop interval condition excludes centered splits at every strict
interior local minimum above the common bridge endpoint. -/
theorem hasNoEqualSplit_at_endpointDrop_of_rationalIntervalArgminCondition
    (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hrat : HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop f) :
    ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I => f t) m → f 1 < f m →
      (m : ℝ) - (excursionLeftBoundary f m : ℝ) ≠
        (excursionRightBoundary f m : ℝ) - (m : ℝ) := by
  intro m hm₀ hm₁ hmin hdrop
  obtain ⟨p, q, hp, hpm, hmq, hq, huniq⟩ :=
    exists_rational_interval_isolating_localMin f hprops hm₀ hm₁ hmin
  have hp0 : (0 : ℝ) ≤ p := le_of_lt (by exact_mod_cast hp)
  have hp1 : (p : ℝ) ≤ 1 := le_of_lt (lt_trans hpm hmq |>.trans hq)
  have hq0 : (0 : ℝ) ≤ q := le_trans (le_of_lt hm₀) hmq.le
  have hq1 : (q : ℝ) ≤ 1 := le_of_lt hq
  let a : I := excursionRationalUnitPoint p (by exact_mod_cast hp0)
    (by exact_mod_cast hp1)
  let b : I := excursionRationalUnitPoint q (by exact_mod_cast hq0)
    (by exact_mod_cast hq1)
  have habR : (a : ℝ) < (b : ℝ) := by
    simpa [a, b, excursionRationalUnitPoint] using (lt_trans hpm hmq)
  have ham : (a : ℝ) ≤ (m : ℝ) := by
    simpa [a, excursionRationalUnitPoint] using hpm.le
  have hmb : (m : ℝ) ≤ (b : ℝ) := by
    simpa [b, excursionRationalUnitPoint] using hmq.le
  have huniq' : ∀ t : I, (a : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (b : ℝ) →
      t ≠ m → f m < f t := by
    intro t hat htb hne
    apply huniq t _ _ hne
    · simpa [a, excursionRationalUnitPoint] using hat
    · simpa [b, excursionRationalUnitPoint] using htb
  have harg : affineIntervalFirstArgmin f a b = m :=
    affineIntervalFirstArgmin_eq_of_unique_minimum f a b m habR ham hmb huniq'
  have hpq : p < q := by exact_mod_cast lt_trans hpm hmq
  have hqQ : q < 1 := by exact_mod_cast hq
  have hUnequal : (rationalIntervalSplitDurations f a b).1 ≠
      (rationalIntervalSplitDurations f a b).2 := by
    have hvalid := hrat p q
    have hvalid' : a < affineIntervalFirstArgmin f a b →
        affineIntervalFirstArgmin f a b < b →
        f 1 < f (affineIntervalFirstArgmin f a b) →
        (rationalIntervalSplitDurations f a b).1 ≠
          (rationalIntervalSplitDurations f a b).2 := by
      simpa [rationalIntervalArgminDropSplitUnequal, hp, hpq, hqQ, a, b] using hvalid
    apply hvalid'
    · rw [harg]
      exact_mod_cast hpm
    · rw [harg]
      exact_mod_cast hmq
    · rw [harg]
      exact hdrop
  have hUnequalM : (m : ℝ) - rationalExcursionLeftBoundary f m ≠
      rationalExcursionRightBoundary f m - (m : ℝ) := by
    simpa [rationalIntervalSplitDurations, harg] using hUnequal
  intro heq
  apply hUnequalM
  rw [rationalExcursionLeftBoundary_eq f m,
    rationalExcursionRightBoundary_eq f m]
  exact heq

/-- A fixed cyclic shift of a Brownian bridge has the same finite-dimensional laws. -/
theorem map_cyclicShift_bridge_finiteDimensional_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (τ : I) (J : Finset I) :
    P.map (fun ω => J.restrict fun t =>
      bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ) =
      P.map (fun ω => J.restrict fun t => bridgePath W hcont ω t) := by
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let C : I → Ω → ℝ := fun t ω => B (cyclicPoint τ t) ω - B τ ω
  have hB : IsGaussianProcess B P := by
    exact isGaussianProcess_bridgePath hW hcont
  have hC : IsGaussianProcess C P := by
    exact isGaussianProcess_subtractedReindex hB (cyclicPoint τ) τ
  have hmean : ∀ t, ∫ ω, C t ω ∂P = ∫ ω, B t ω ∂P := by
    intro t
    rw [integral_cyclicShift_bridge_eq_zero hW hcont τ t,
      integral_bridgePath_eq_zero hW hcont t]
  have hcov : ∀ s t, cov[C s, C t; P] = cov[B s, B t; P] := by
    intro s t
    rw [covariance_cyclicShift_bridge hW hcont τ s t,
      covariance_bridgePath hW hcont s t]
  simpa only [B, C] using
    (map_restrict_eq_of_gaussianProcess_moments hC hB hmean
      hcov J)

/-- A measurable continuous-path version of a fixed cyclic shift of a Brownian bridge has the
Brownian bridge path law. -/
theorem exists_measurable_cyclicShift_bridgePath_with_bridge_law {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (τ : I) :
    ∃ V : Ω → C(I, ℝ), Measurable V ∧
      (∀ᵐ ω ∂P, ∀ t : I,
        V ω t = bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ) ∧
      P.map V = P.map (bridgePath W hcont) := by
  obtain ⟨V, hV, hVeq⟩ :=
    exists_measurable_cyclicShift_bridgePath_version hW hcont τ
  have hVraw : AEMeasurable (fun ω => (V ω : I → ℝ)) P := by
    have hc : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
      apply Measurable.of_eval
      intro t
      exact (continuous_eval_const t).measurable
    exact hc.comp_aemeasurable hV.aemeasurable
  have hBraw : AEMeasurable (fun ω => (bridgePath W hcont ω : I → ℝ)) P := by
    have hc : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
      apply Measurable.of_eval
      intro t
      exact (continuous_eval_const t).measurable
    exact hc.comp_aemeasurable (aemeasurable_bridgePath hW hcont)
  have hfin : ∀ J : Finset I,
      P.map (fun ω => J.restrict (V ω : I → ℝ)) =
        P.map (fun ω => J.restrict (bridgePath W hcont ω : I → ℝ)) := by
    intro J
    calc
      P.map (fun ω => J.restrict (V ω : I → ℝ)) =
          P.map (fun ω => J.restrict
            (fun t => bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ)) := by
        apply Measure.map_congr
        filter_upwards [hVeq] with ω hω
        funext i
        exact hω i
      _ = P.map (fun ω => J.restrict (bridgePath W hcont ω : I → ℝ)) :=
        map_cyclicShift_bridge_finiteDimensional_eq hW hcont τ J
  have hraw := map_eq_of_all_finite_restrictions hVraw hBraw hfin
  have hPath := map_eq_of_raw_path_map_eq (aemeasurable_bridgePath hW hcont)
    hV.aemeasurable hraw.symm
  exact ⟨V, hV, hVeq, hPath.symm⟩

/-- Almost-sure measurable path properties transfer across equality in continuous-path law. -/
theorem ae_path_property_of_equal_law {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (e : Ω → C(I, ℝ)) (V : Ω' → C(I, ℝ))
    (he : AEMeasurable e P) (hV : AEMeasurable V P')
    (hlaw : P.map e = P'.map V)
    {A : Set C(I, ℝ)} (hA : MeasurableSet A)
    (hprop : ∀ᵐ ω' ∂P', V ω' ∉ A) :
    ∀ᵐ ω ∂P, e ω ∉ A := by
  have hzeroV : P' {ω' | V ω' ∈ A} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hprop] with ω' hω'
    exact hω'
  have hzeroE : P {ω | e ω ∈ A} = 0 := by
    calc
      P {ω | e ω ∈ A} = (P.map e) A := by
        symm
        exact Measure.map_apply_of_aemeasurable he hA
      _ = (P'.map V) A := by rw [hlaw]
      _ = P' {ω' | V ω' ∈ A} := Measure.map_apply_of_aemeasurable hV hA
      _ = 0 := hzeroV
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzeroE] with ω hω
  simpa using hω

/-- A fixed cyclic shift of a Brownian bridge almost surely satisfies the measurable
endpoint-drop split condition. -/
theorem ae_cyclicShift_bridge_no_equal_split_at_drop_rationalIntervalArgmin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (τ : I) :
    ∃ V : Ω → C(I, ℝ), Measurable V ∧
      (∀ᵐ ω ∂P, ∀ t : I,
        V ω t = bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ) ∧
      (∀ᵐ ω ∂P,
        HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop (V ω)) ∧
      (∀ᵐ ω ∂P,
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima (V ω)) := by
  obtain ⟨V, hV, hVeq, hlaw⟩ :=
    exists_measurable_cyclicShift_bridgePath_with_bridge_law hW hcont τ
  have hbridge : ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop
        (bridgePath W hcont ω) :=
    ae_bridgePath_no_equal_split_at_drop_rationalIntervalArgmin hW hcont
  have hbridge' : ∀ᵐ ω ∂P,
      bridgePath W hcont ω ∉
        {f | HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop f}ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hbridge
  have hVprop : ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop (V ω) := by
    have h := ae_path_property_of_equal_law V (bridgePath W hcont)
      hV.aemeasurable (aemeasurable_bridgePath hW hcont) hlaw
      (measurableSet_hasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop.compl)
      hbridge'
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using h
  have hbridgeNoTie : ∀ᵐ ω ∂P, ¬ HasRationalMinTie (bridgePath W hcont ω) :=
    LISPowerLaw.Proofs.Regularity.ae_brownianBridge_not_hasRationalMinTie hW hcont
  have hVnoTie : ∀ᵐ ω ∂P, ¬ HasRationalMinTie (V ω) :=
    ae_path_property_of_equal_law V (bridgePath W hcont)
      hV.aemeasurable (aemeasurable_bridgePath hW hcont) hlaw
      measurableSet_hasRationalMinTie (by simpa using hbridgeNoTie)
  have hVstrict : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima (V ω) := by
    filter_upwards [hVnoTie] with ω hω
    exact LISPowerLaw.Proofs.Regularity.hasStrictDistinctInteriorLocalMinima_of_not_hasRationalMinTie
      (V ω) hω
  exact ⟨V, hV, hVeq, hVprop, hVstrict⟩

/-- Simultaneously, every rationally selected fixed cyclic cut of a Brownian bridge has a
continuous version satisfying the endpoint-drop split condition and the defining cyclic formula. -/
theorem ae_bridgePath_all_rational_cyclicCuts_endpointDrop {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ r : {r : ℚ // 0 < r ∧ r < 1},
      ∃ F : C(I, ℝ),
        (∀ t : I, F t = bridgePath W hcont ω
          (cyclicPoint (excursionRationalUnitPoint r.1
            (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
            bridgePath W hcont ω (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
        HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop F ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima F ∧
        (∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
          IsLocalMin (fun t : I => F t) m → F 1 < F m →
          (m : ℝ) - (excursionLeftBoundary F m : ℝ) ≠
            (excursionRightBoundary F m : ℝ) - (m : ℝ)) := by
  apply ae_all_iff.mpr
  intro r
  let τ : I := excursionRationalUnitPoint r.1
    (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)
  obtain ⟨V, _hV, hVeq, hprop, hstrict⟩ :=
    ae_cyclicShift_bridge_no_equal_split_at_drop_rationalIntervalArgmin hW hcont τ
  filter_upwards [hVeq, hprop, hstrict] with ω heq hgood hminima
  refine ⟨V ω, ?_, hgood, hminima, ?_⟩
  exact heq
  intro m hm₀ hm₁ hm fdrop
  exact hasNoEqualSplit_at_endpointDrop_of_rationalIntervalArgminCondition
    (V ω) hminima hgood m hm₀ hm₁ hm fdrop

/-- A fixed cyclic shift of a Brownian bridge inherits the measurable two-sided split event from
the bridge path law. -/
theorem ae_cyclicShift_bridge_no_equal_split_at_rationalIntervalArgminWithBelowSides
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (τ : I) :
    ∃ V : Ω → C(I, ℝ), Measurable V ∧
      (∀ᵐ ω ∂P, ∀ t : I,
        V ω t = bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ) ∧
      (∀ᵐ ω ∂P,
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (V ω)) := by
  obtain ⟨V, hV, hVeq, hlaw⟩ :=
    exists_measurable_cyclicShift_bridgePath_with_bridge_law hW hcont τ
  have hbridge : ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides
        (bridgePath W hcont ω) :=
    ae_bridgePath_no_equal_split_at_rationalIntervalArgminWithBelowSides hW hcont
  have hbridge' : ∀ᵐ ω ∂P,
      bridgePath W hcont ω ∉
        {f | HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f}ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hbridge
  have hVprop : ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (V ω) := by
    have h := ae_path_property_of_equal_law V (bridgePath W hcont)
      hV.aemeasurable (aemeasurable_bridgePath hW hcont) hlaw
      (measurableSet_hasNoEqualSplitAtRationalIntervalArgminWithBelowSides.compl)
      hbridge'
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using h
  exact ⟨V, hV, hVeq, hVprop⟩

/-- On one full-measure event, every rational fixed cut of the bridge has a continuous version
satisfying the two-sided split condition and the defining cyclic formula. -/
theorem ae_bridgePath_all_rational_cyclicCuts_twoSided {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ r : {r : ℚ // 0 < r ∧ r < 1},
      ∃ F : C(I, ℝ),
        (∀ t : I, F t = bridgePath W hcont ω
          (cyclicPoint (excursionRationalUnitPoint r.1
            (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
            bridgePath W hcont ω (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides F := by
  apply ae_all_iff.mpr
  intro r
  let τ : I := excursionRationalUnitPoint r.1
    (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)
  obtain ⟨V, _hV, hVeq, hprop⟩ :=
    ae_cyclicShift_bridge_no_equal_split_at_rationalIntervalArgminWithBelowSides
      hW hcont τ
  filter_upwards [hVeq, hprop] with ω heq hgood
  exact ⟨V ω, heq, hgood⟩

/-- Every rational cyclic cut can be represented by one continuous path version carrying both the
two-sided split event and strict distinctness of its interior local-minimum values. -/
theorem ae_bridgePath_all_rational_cyclicCuts_twoSided_strict {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ r : {r : ℚ // 0 < r ∧ r < 1},
      ∃ F : C(I, ℝ),
        (∀ t : I, F t = bridgePath W hcont ω
          (cyclicPoint (excursionRationalUnitPoint r.1
            (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
            bridgePath W hcont ω (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides F ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima F := by
  filter_upwards [ae_bridgePath_all_rational_cyclicCuts_twoSided hW hcont,
    ae_bridgePath_all_rational_cyclicCuts_endpointDrop hW hcont] with ω htwo hdrop
  intro r
  obtain ⟨F, hF, htwoF⟩ := htwo r
  obtain ⟨G, hG, _hdropG, hstrictG, _hsplitG⟩ := hdrop r
  have hFG : F = G := by
    apply ContinuousMap.ext
    intro t
    rw [hF t, hG t]
  exact ⟨G, hG, by simpa [hFG] using htwoF, hstrictG⟩

/-- A continuous version of the Vervaat transform of a Brownian bridge almost surely satisfies
the two-sided rational interval event. -/
theorem ae_vervaat_brownianBridge_twoSidedRationalIntervalArgmin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∃ V : Ω → C(I, ℝ), Measurable V ∧
      (∀ᵐ ω ∂P, ∀ t : I,
        V ω t = LISPowerLaw.vervaat (bridgePath W hcont ω) t) ∧
      (∀ᵐ ω ∂P,
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (V ω)) := by
  let Vraw : Ω → I → ℝ := fun ω => LISPowerLaw.vervaat (bridgePath W hcont ω)
  have hVraw : AEMeasurable Vraw P := by
    exact LISPowerLaw.Proofs.BridgeDecomp.measurable_vervaat_raw.aemeasurable.comp_aemeasurable
      (aemeasurable_bridgePath hW hcont)
  have hVcont : ∀ᵐ ω ∂P, Continuous (Vraw ω) := by
    simpa [Vraw] using ae_continuous_vervaat_bridge hW hcont
  obtain ⟨V, hV, hVeq⟩ :=
    LISPowerLaw.Proofs.Regularity.exists_measurable_continuous_path_version hVraw hVcont
  have hcuts : ∀ᵐ ω ∂P,
      ∀ r : {r : ℚ // 0 < r ∧ r < 1},
        ∃ G : C(I, ℝ),
          (∀ t : I, G t = bridgePath W hcont ω
            (cyclicPoint (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
              bridgePath W hcont ω (excursionRationalUnitPoint r.1
                (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
          HasNoEqualSplitAtRationalIntervalArgminWithBelowSides G ∧
          LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima G :=
    ae_bridgePath_all_rational_cyclicCuts_twoSided_strict hW hcont
  have hpos : ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      0 < Vraw ω t := by
    simpa [Vraw] using ae_vervaat_brownianBridge_pos_interior hW hcont
  have hzero : ∀ᵐ ω ∂P, Vraw ω 0 = 0 ∧ Vraw ω 1 = 0 := by
    filter_upwards [ae_bridgePath_endpoints_eq hW hcont] with ω hend
    exact vervaat_endpoints_zero (bridgePath W hcont ω) hend
  have hgood : ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (V ω) := by
    filter_upwards [hcuts, hpos, hzero, hVcont, hVeq,
      ae_brownianBridge_distinct_local_min_values hW hcont,
      ae_brownianBridge_zero_not_localMin hW hcont,
      ae_bridgePath_endpoints_eq hW hcont] with
      ω hcutsω hposω hzeroω hcontω heqω hdistinct hnotmin0 hend
    let f : C(I, ℝ) := bridgePath W hcont ω
    let τ : I := LISPowerLaw.firstArgmin f
    let E : C(I, ℝ) := ⟨Vraw ω, hcontω⟩
    have hE : ∀ t : I, E t = cyclicShiftUnitInterval f τ t := by
      intro t
      dsimp [E, Vraw, f, τ, LISPowerLaw.vervaat, cyclicShiftUnitInterval,
        rotateUnitInterval]
    have hunique := bridge_global_min_unique_interior f
      (by simpa [f] using hdistinct) (by simpa [f] using hnotmin0)
      (by simpa [f] using hend)
    have hEzero0 : E 0 = 0 := by
      simpa [E, Vraw] using hzeroω.1
    have hEzero1 : E 1 = 0 := by
      simpa [E, Vraw] using hzeroω.2
    have hbelow : ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
        IsLocalMin (fun t : I => E t) m →
        ({t : I | t ≤ m ∧ E t < E m}).Nonempty ∧
          ({t : I | m ≤ t ∧ E t < E m}).Nonempty := by
      intro m hm₀ hm₁ _
      have hside := belowSets_and_positiveLeftBoundary_of_positiveInterior E hEzero0 hEzero1
        (by simpa [E] using hposω) hm₀ hm₁
      exact ⟨hside.1, hside.2.1⟩
    have hgpos : ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
        IsLocalMin (fun t : I => E t) m →
        0 < (excursionLeftBoundary E m : ℝ) := by
      intro m hm₀ hm₁ _
      exact (belowSets_and_positiveLeftBoundary_of_positiveInterior E hEzero0 hEzero1
        (by simpa [E] using hposω) hm₀ hm₁).2.2
    have hcutsω' : ∀ r : {r : ℚ // 0 < r ∧ r < 1},
        ∃ G : C(I, ℝ),
          (∀ t : I, G t = f (cyclicPoint
            (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
              f (excursionRationalUnitPoint r.1
                (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
          LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima G ∧
          HasNoEqualSplitAtRationalIntervalArgminWithBelowSides G := by
      intro r
      obtain ⟨G, hG, hratG, hstrictG⟩ := hcutsω r
      exact ⟨G, hG, hstrictG, hratG⟩
    have hno : HasNoEqualSplit E := hasNoEqualSplit_of_absoluteRationalCuts
      f E τ (by simpa [f] using hend) hE hcutsω' hunique.1.2 hbelow hgpos
    have hVpath : V ω = E := by
      apply ContinuousMap.ext
      intro t
      exact congrFun heqω t
    simpa [hVpath] using rationalIntervalArgminWithBelowSides_of_hasNoEqualSplit E hno
  have hVpoint : ∀ᵐ ω ∂P, ∀ t : I,
      V ω t = LISPowerLaw.vervaat (bridgePath W hcont ω) t := by
    filter_upwards [hVeq] with ω heq
    intro t
    exact congrFun heq t
  exact ⟨V, hV, hVpoint, hgood⟩
/-- The measurable two-sided rational interval event transfers across equality in continuous-path
law. -/
theorem ae_twoSidedRationalIntervalArgmin_of_equal_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (e : Ω → C(I, ℝ)) (V : Ω' → C(I, ℝ))
    (he : Measurable e) (hV : Measurable V)
    (hlaw : P.map e = P'.map V)
    (hprop : ∀ᵐ ω' ∂P',
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (V ω')) :
    ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (e ω) := by
  let Bad : Set C(I, ℝ) :=
    {f | ¬ HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f}
  have hBad : MeasurableSet Bad := by
    exact measurableSet_hasNoEqualSplitAtRationalIntervalArgminWithBelowSides.compl
  have hbadV : P' {ω' | V ω' ∈ Bad} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hprop] with ω' hω'
    simpa [Bad] using hω'
  have hbadE : P {ω | e ω ∈ Bad} = 0 := by
    calc
      P {ω | e ω ∈ Bad} = (P.map e) Bad := by
        symm
        exact Measure.map_apply_of_aemeasurable he.aemeasurable hBad
      _ = (P'.map V) Bad := by rw [hlaw]
      _ = P' {ω' | V ω' ∈ Bad} :=
        Measure.map_apply_of_aemeasurable hV.aemeasurable hBad
      _ = 0 := hbadV
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbadE] with ω hω
  simpa [Bad] using hω

/-- The two-sided rational interval event gives the excursion no-equal-split property directly
once the excursion's interior local minima have strict sublevel points on both sides. -/
theorem ae_no_equal_split_of_ae_twoSidedRationalIntervalArgminCondition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hrat : ∀ᵐ ω ∂P,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (e ω)) :
    ∀ᵐ ω ∂P, HasNoEqualSplit (e ω) := by
  filter_upwards [LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he,
    ae_excursion_below_sets_nonempty e he_meas he, hrat] with ω hprops hbelow hratω
  exact hasNoEqualSplit_of_twoSidedRationalIntervalArgminCondition
    (e ω) hprops hbelow hratω

/-- Almost every Brownian excursion has no equal adjacent excursion durations at any interior local
minimum. -/
theorem ae_no_equal_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, HasNoEqualSplit (e ω) := by
  have heOrig := he
  rcases he with ⟨Ω', mΩ', P', W, hcont, hP, hP', hW, heRaw, hvRaw, hlaw⟩
  obtain ⟨V, hV, hVpoint, hVprop⟩ :=
    ae_vervaat_brownianBridge_twoSidedRationalIntervalArgmin hW hcont
  have heC : Measurable e := ContinuousMap.measurable_iff_eval.2 he_meas
  have hrawLaw : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω' => (V ω' : I → ℝ)) := by
    calc
      P.map (fun ω => (e ω : I → ℝ)) =
          P'.map (fun ω' => LISPowerLaw.vervaat (bridgePath W hcont ω')) := hlaw
      _ = P'.map (fun ω' => (V ω' : I → ℝ)) := by
        apply Measure.map_congr
        filter_upwards [hVpoint] with ω' hω'
        funext t
        exact (hω' t).symm
  have hpathLaw := @map_eq_of_raw_path_map_eq Ω Ω' inferInstance mΩ' P P'
    hP hP' e V heC.aemeasurable hV.aemeasurable hrawLaw
  have hrat := ae_twoSidedRationalIntervalArgmin_of_equal_law
    e V heC hV hpathLaw hVprop
  exact ae_no_equal_split_of_ae_twoSidedRationalIntervalArgminCondition
    e he_meas heOrig hrat
end LISPowerLaw.Proofs.ExcursionRegularity

end
