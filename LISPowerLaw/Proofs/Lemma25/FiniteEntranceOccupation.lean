module

public import LISPowerLaw.Proofs.Lemma25.PotentialBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25
/-- The time-dependent probability of a fixed closed band is measurable.
Write the band as the difference of two nested sublevel events; both
sublevel probabilities are antitone in time along monotone paths. -/
theorem subordinator_closed_band_probability_toReal_measurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (r : ℝ) :
    Measurable (fun t : ℝ≥0 =>
      (P {ω | η t ω ∈ Set.Icc r (r + 1)}).toReal) := by
  have hmono : ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => η t ω) := by
    filter_upwards [hη.2.1] with ω hω
    exact hω.2.1
  have hle : Antitone (fun t : ℝ≥0 => P {ω | η t ω ≤ r + 1}) :=
    state_sublevel_measure_antitone P η (r + 1) hmono
  have hlt : Antitone (fun t : ℝ≥0 => P {ω | η t ω < r}) := by
    intro s t hst
    apply measure_mono_ae
    filter_upwards [hmono] with ω hω hωt
    exact lt_of_le_of_lt (hω hst) hωt
  have hle_meas : Measurable (fun t : ℝ≥0 =>
      (P {ω | η t ω ≤ r + 1}).toReal) := by
    exact ENNReal.measurable_toReal.comp hle.measurable
  have hlt_meas : Measurable (fun t : ℝ≥0 =>
      (P {ω | η t ω < r}).toReal) := by
    exact ENNReal.measurable_toReal.comp hlt.measurable
  have hband (t : ℝ≥0) :
      (P {ω | η t ω ∈ Set.Icc r (r + 1)}).toReal =
        (P {ω | η t ω ≤ r + 1}).toReal -
          (P {ω | η t ω < r}).toReal := by
    let A : Set Ω := {ω | η t ω ≤ r + 1}
    let B : Set Ω := {ω | η t ω < r}
    have hsub : B ⊆ A := by
      intro ω hω
      dsimp [A, B] at *
      linarith
    have hBmeas : NullMeasurableSet B P := by
      dsimp [B]
      exact (subordinator_time_aemeasurable P η ν hη t).nullMeasurableSet_preimage
        (measurableSet_lt measurable_id measurable_const)
    have hBfin : P B ≠ ∞ := by
      apply ne_of_lt
      calc
        P B ≤ P Set.univ := measure_mono (Set.subset_univ B)
        _ = 1 := hη.1.measure_univ
        _ < ∞ := ENNReal.one_lt_top
    have hdiff : P (A \ B) = P A - P B :=
      measure_sdiff hsub hBmeas hBfin
    have hset : {ω | η t ω ∈ Set.Icc r (r + 1)} = A \ B := by
      ext ω
      change (r ≤ η t ω ∧ η t ω ≤ r + 1) ↔
        (η t ω ≤ r + 1 ∧ ¬ η t ω < r)
      constructor
      · rintro ⟨hlo, hhi⟩
        exact ⟨hhi, not_lt.mpr hlo⟩
      · rintro ⟨hhi, hlo⟩
        exact ⟨le_of_not_gt hlo, hhi⟩
    rw [hset, hdiff]
    have hPA : P A < ∞ := by
      calc
        P A ≤ P Set.univ := measure_mono (Set.subset_univ A)
        _ = 1 := hη.1.measure_univ
        _ < ∞ := ENNReal.one_lt_top
    rw [ENNReal.toReal_sub_of_le (measure_mono hsub) hPA.ne]
  have hEq : (fun t : ℝ≥0 =>
      (P {ω | η t ω ∈ Set.Icc r (r + 1)}).toReal) = fun t =>
      (P {ω | η t ω ≤ r + 1}).toReal - (P {ω | η t ω < r}).toReal := by
    funext t
    exact hband t
  rw [hEq]
  exact hle_meas.sub hlt_meas

/-- The probability of the initial unit band decreases with time, since the
subordinator starts at zero and has nondecreasing paths. -/
theorem subordinator_initial_unit_band_probability_toReal_antitone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) :
    Antitone (fun t : ℝ =>
      (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal) := by
  intro s t hst
  have hmono : ∀ᵐ ω ∂P, Monotone (fun u : ℝ≥0 => η u ω) := by
    filter_upwards [hη.2.1] with ω hω
    exact hω.2.1
  have hsub := state_sublevel_measure_antitone P η 1 hmono
  have hmeasure_eq (u : ℝ≥0) :
      P {ω | η u ω ∈ Set.Icc (0 : ℝ) 1} = P {ω | η u ω ≤ 1} := by
    apply measure_congr
    filter_upwards [hη.2.1] with ω hω
    have hnonneg : 0 ≤ η u ω := by
      rw [← hω.1]
      exact hω.2.1 bot_le
    simp only [Set.mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨hnonneg, h⟩⟩
  have hfinite (u : ℝ≥0) : P {ω | η u ω ≤ 1} ≠ ∞ := by
    apply ne_of_lt
    calc
      P {ω | η u ω ≤ 1} ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := hη.1.measure_univ
      _ < ∞ := ENNReal.one_lt_top
  calc
    _ = (P {ω | η (Real.toNNReal t) ω ≤ 1}).toReal :=
      congrArg ENNReal.toReal (hmeasure_eq _)
    _ ≤ (P {ω | η (Real.toNNReal s) ω ≤ 1}).toReal :=
      ENNReal.toReal_mono (hfinite _) (hsub (Real.toNNReal_mono hst))
    _ = _ := congrArg ENNReal.toReal (hmeasure_eq _).symm

/-- Closed-band probabilities are bounded measurable functions of time, hence
are interval integrable on every finite interval. -/
theorem subordinator_closed_band_probability_toReal_intervalIntegrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (r a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal)
      volume a b := by
  let q : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal
  have hmeas : Measurable q := by
    dsimp [q]
    exact (subordinator_closed_band_probability_toReal_measurable P η ν hη r).comp
      measurable_real_toNNReal
  have hbound : ∀ t, ‖q t‖ ≤ 1 := by
    intro t
    have hnonneg : 0 ≤ q t := ENNReal.toReal_nonneg
    have hprob : P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)} ≤ 1 := by
      calc
        P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)} ≤ P Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := hη.1.measure_univ
    have hle : q t ≤ 1 := ENNReal.toReal_mono (ne_of_lt ENNReal.one_lt_top) hprob
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, hle⟩
  have hI : IntegrableOn q (Set.Icc a b) volume :=
    Measure.integrableOn_of_bounded (by finiteness) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  change IntervalIntegrable q volume a b
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hI

/-- Any globally measurable real function bounded by a constant is interval
integrable on a finite interval. -/
theorem intervalIntegrable_of_measurable_bounded
    (f : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hmeas : Measurable f) (hbound : ∀ t, ‖f t‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
  apply Measure.integrableOn_of_bounded (μ := volume) (s := Set.Icc a b)
    (by finiteness) hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall hbound

/-- Integrating the shifted grid sums over one mesh cell exactly recovers the
occupation integral over the corresponding finite time horizon. -/
theorem intervalIntegral_shifted_grid_sum_eq
    (f : ℝ → ℝ) (δ : ℝ) (N : ℕ)
    (hint : ∀ i < N,
      IntervalIntegrable f volume (δ * (i : ℝ)) (δ * ((i + 1 : ℕ) : ℝ))) :
    ∑ i ∈ Finset.range N,
      ∫ s in (0 : ℝ)..δ, f (s + δ * (i : ℝ)) =
    ∫ t in (0 : ℝ)..(δ * (N : ℝ)), f t := by
  calc
    _ = ∑ i ∈ Finset.range N,
        ∫ t in δ * (i : ℝ)..δ * ((i + 1 : ℕ) : ℝ), f t := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [intervalIntegral.integral_comp_add_right]
          congr 1
          · simp
          · have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by norm_num
            rw [hcast]
            ring
    _ = ∫ t in δ * (0 : ℝ)..δ * (N : ℝ), f t :=
      by
        simpa using (intervalIntegral.sum_integral_adjacent_intervals
          (f := f) (μ := volume) (a := fun k => δ * (k : ℝ)) (n := N)
          (fun i hi => hint i hi))
    _ = ∫ t in (0 : ℝ)..(δ * (N : ℝ)), f t := by simp

/-- A pointwise shifted-grid estimate integrates to a finite-horizon
occupation estimate. -/
theorem intervalIntegral_shifted_grid_bound
    (f g : ℝ → ℝ) (δ : ℝ) (N : ℕ)
    (hδ : 0 ≤ δ)
    (hf : ∀ i < N,
      IntervalIntegrable f volume (δ * (i : ℝ)) (δ * ((i + 1 : ℕ) : ℝ)))
    (hfshift : ∀ i < N,
      IntervalIntegrable (fun s => f (s + δ * (i : ℝ))) volume 0 δ)
    (hfsum : IntervalIntegrable
      (fun s => ∑ i ∈ Finset.range N, f (s + δ * (i : ℝ))) volume 0 δ)
    (hpoint : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ∑ i ∈ Finset.range N, f (s + δ * (i : ℝ)) ≤
        ∑ i ∈ Finset.range N, g (δ * (i : ℝ))) :
    ∫ t in (0 : ℝ)..(δ * (N : ℝ)), f t ≤
      δ * ∑ i ∈ Finset.range N, g (δ * (i : ℝ)) := by
  have hconst : IntervalIntegrable
      (fun _ : ℝ => ∑ i ∈ Finset.range N, g (δ * (i : ℝ))) volume 0 δ :=
    intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on hδ hfsum hconst hpoint
  have htiling := intervalIntegral_shifted_grid_sum_eq f δ N hf
  rw [intervalIntegral.integral_finsetSum (fun i hi => hfshift i
      (Finset.mem_range.mp hi))] at hint
  rw [htiling] at hint
  have hconstInt :
      ∫ s in (0 : ℝ)..δ,
        (∑ i ∈ Finset.range N, g (δ * (i : ℝ))) =
      δ * ∑ i ∈ Finset.range N, g (δ * (i : ℝ)) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  simpa [hconstInt] using hint

/-- For an antitone nonnegative function, the right-endpoint grid sum is
bounded by the integral over the grid's time horizon. -/
theorem intervalIntegral_antitone_right_grid_sum_le
    (q : ℝ → ℝ) (δ : ℝ) (N : ℕ)
    (hδ : 0 ≤ δ) (hq : Antitone q)
    (hint : ∀ i < N,
      IntervalIntegrable q volume (δ * (i : ℝ)) (δ * ((i + 1 : ℕ) : ℝ))) :
    δ * ∑ i ∈ Finset.range N, q (δ * ((i + 1 : ℕ) : ℝ)) ≤
      ∫ t in (0 : ℝ)..(δ * (N : ℝ)), q t := by
  have hterm : ∀ i < N,
      δ * q (δ * ((i + 1 : ℕ) : ℝ)) ≤
        ∫ t in δ * (i : ℝ)..δ * ((i + 1 : ℕ) : ℝ), q t := by
    intro i hi
    let a := δ * (i : ℝ)
    let b := δ * ((i + 1 : ℕ) : ℝ)
    have hab : a ≤ b := by
      dsimp [a, b]
      apply mul_le_mul_of_nonneg_left _ hδ
      exact_mod_cast Nat.le_succ i
    have hqint := hint i hi
    have hconst : IntervalIntegrable (fun _ : ℝ => q b) volume a b :=
      intervalIntegrable_const
    have hpoint : ∀ t ∈ Set.Icc a b, q b ≤ q t := by
      intro t ht
      apply hq
      exact ht.2
    have hmono := intervalIntegral.integral_mono_on hab hconst hqint hpoint
    have hval : (∫ t in a..b, q b) = δ * q b := by
      rw [intervalIntegral.integral_const]
      rw [show b - a = δ by
        dsimp [a, b]
        rw [show ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 by norm_num]
        ring]
      simp [smul_eq_mul]
    calc
      δ * q b = ∫ t in a..b, q b := hval.symm
      _ ≤ ∫ t in a..b, q t := hmono
  calc
    δ * ∑ i ∈ Finset.range N, q (δ * ((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range N,
          δ * q (δ * ((i + 1 : ℕ) : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range N,
          ∫ t in δ * (i : ℝ)..δ * ((i + 1 : ℕ) : ℝ), q t := by
            apply Finset.sum_le_sum
            intro i hi
            exact hterm i (Finset.mem_range.mp hi)
    _ = ∫ t in δ * (0 : ℝ)..δ * (N : ℝ), q t := by
      simpa using (intervalIntegral.sum_integral_adjacent_intervals
        (f := q) (μ := volume) (a := fun i => δ * (i : ℝ)) (n := N)
        (fun i hi => hint i hi))
    _ = ∫ t in (0 : ℝ)..(δ * (N : ℝ)), q t := by simp

/-- The left-endpoint sum differs from the antitone integral by at most its
first rectangle. -/
theorem intervalIntegral_antitone_left_grid_sum_le
    (q : ℝ → ℝ) (δ : ℝ) (N : ℕ)
    (hδ : 0 ≤ δ) (hq : Antitone q)
    (hint : ∀ i < N,
      IntervalIntegrable q volume (δ * (i : ℝ)) (δ * ((i + 1 : ℕ) : ℝ))) :
    δ * ∑ i ∈ Finset.range (N + 1), q (δ * (i : ℝ)) ≤
      δ * q 0 + ∫ t in (0 : ℝ)..(δ * (N : ℝ)), q t := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero]
  calc
    δ * (∑ i ∈ Finset.range N, q (δ * ((i + 1 : ℕ) : ℝ)) + q 0) =
        δ * q 0 + δ * ∑ i ∈ Finset.range N,
          q (δ * ((i + 1 : ℕ) : ℝ)) := by ring
    _ ≤ δ * q 0 + ∫ t in (0 : ℝ)..(δ * (N : ℝ)), q t := by
      simpa [add_comm] using add_le_add_left
        (intervalIntegral_antitone_right_grid_sum_le q δ N hδ hq hint) (δ * q 0)

/-- Combining the shifted-grid comparison with antitonicity of the initial
occupation bounds a longer-horizon band integral by the initial potential
plus one mesh-cell error. -/
theorem intervalIntegral_shifted_occupation_le
    (f g : ℝ → ℝ) (δ : ℝ) (N : ℕ)
    (hδ : 0 ≤ δ) (hganti : Antitone g)
    (hf : ∀ i < N + 1,
      IntervalIntegrable f volume (δ * (i : ℝ)) (δ * ((i + 1 : ℕ) : ℝ)))
    (hfshift : ∀ i < N + 1,
      IntervalIntegrable (fun s => f (s + δ * (i : ℝ))) volume 0 δ)
    (hfsum : IntervalIntegrable
      (fun s => ∑ i ∈ Finset.range (N + 1), f (s + δ * (i : ℝ))) volume 0 δ)
    (hg : ∀ i < N,
      IntervalIntegrable g volume (δ * (i : ℝ)) (δ * ((i + 1 : ℕ) : ℝ)))
    (hpoint : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ∑ i ∈ Finset.range (N + 1), f (s + δ * (i : ℝ)) ≤
        ∑ i ∈ Finset.range (N + 1), g (δ * (i : ℝ))) :
    ∫ t in (0 : ℝ)..(δ * ((N + 1 : ℕ) : ℝ)), f t ≤
      δ * g 0 + ∫ t in (0 : ℝ)..(δ * (N : ℝ)), g t := by
  calc
    _ ≤ δ * ∑ i ∈ Finset.range (N + 1), g (δ * (i : ℝ)) :=
      intervalIntegral_shifted_grid_bound f g δ (N + 1) hδ hf hfshift hfsum hpoint
    _ ≤ δ * g 0 + ∫ t in (0 : ℝ)..(δ * (N : ℝ)), g t :=
      intervalIntegral_antitone_left_grid_sum_le g δ N hδ hganti hg

/-- On a monotone path, a visit to `[r,r+1]` is covered by the first sampled
crossing of `r` and an increment of size at most one since that crossing. -/
theorem finite_grid_band_visit_subset_entrance_future
    (X : ℝ≥0 → ℝ) (times : ℕ → ℝ≥0) (htimes : Monotone times)
    (hmono : Monotone X) (i : ℕ) (r : ℝ)
    (hvisit : X (times i) ∈ Set.Icc r (r + 1)) :
    ∃ j ∈ Finset.range (i + 1),
      (∀ k ∈ Finset.range j, X (times k) < r) ∧ r ≤ X (times j) ∧
        X (times i) - X (times j) ∈ Set.Icc (0 : ℝ) 1 := by
  have hcross : ∃ j ∈ Finset.range (i + 1), r ≤ X (times j) :=
    ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hvisit.1⟩
  have hfirst := finite_grid_crossing_event_eq_iUnion_firstEntrance
    (fun t (_ : Unit) => X t) times (i + 1) r
  have hmem : () ∈ ⋃ j ∈ Finset.range (i + 1),
      {ω : Unit | (∀ k ∈ Finset.range j, X (times k) < r) ∧
        r ≤ X (times j)} := by
    rw [← hfirst]
    exact hcross
  rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
  rcases Set.mem_iUnion.mp hj with ⟨hjrange, hfirstj⟩
  change (∀ k ∈ Finset.range j, X (times k) < r) ∧ r ≤ X (times j) at hfirstj
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjrange)
  have hstate : X (times j) ≤ X (times i) :=
    hmono (htimes hji)
  have hdiff : X (times i) - X (times j) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hstate, hvisit.2]
  exact ⟨j, hjrange, hfirstj.1, hfirstj.2, hdiff⟩
/-- The same finite-grid visit estimate holds when the covering is valid
almost everywhere, as it is for a subordinator's path properties. -/
theorem finite_grid_visit_prob_le_entrance_sum_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (i : ℕ) (C : Set Ω) (A : ℕ → Set Ω) (B : ℕ → ℕ → Set Ω)
    (q : ℕ → ℝ≥0∞)
    (hcover : C ≤ᵐ[P] ⋃ j ∈ Finset.range (i + 1), A j ∩ B j i)
    (hfactor : ∀ j ∈ Finset.range (i + 1),
      P (A j ∩ B j i) = P (A j) * q (i - j)) :
    P C ≤ ∑ j ∈ Finset.range (i + 1), P (A j) * q (i - j) := by
  calc
    P C ≤ P (⋃ j ∈ Finset.range (i + 1), A j ∩ B j i) := measure_mono_ae hcover
    _ ≤ ∑ j ∈ Finset.range (i + 1), P (A j ∩ B j i) :=
      measure_biUnion_finset_le (Finset.range (i + 1)) (fun j => A j ∩ B j i)
    _ = ∑ j ∈ Finset.range (i + 1), P (A j) * q (i - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hfactor j hj

/-- The entrance-weighted finite convolution is bounded by the total entrance
mass times the initial finite-grid occupation. -/
theorem finite_triangular_convolution_le_product
    (N : ℕ) (p q : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
      p j * q (i - j) ≤
      (∑ j ∈ Finset.range N, p j) * ∑ k ∈ Finset.range N, q k := by
  classical
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range N).sigma (fun i => Finset.range (i + 1))
  let T : Finset (ℕ × ℕ) :=
    ((Finset.range N) ×ˢ (Finset.range N)).filter
      (fun z => z.1 + z.2 < N)
  have hsum :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1), p j * q (i - j)) =
        ∑ z ∈ S, p z.2 * q (z.1 - z.2) := by
    simp [S, Finset.sum_sigma']
  have hbij :
      ∑ z ∈ S, p z.2 * q (z.1 - z.2) = ∑ z ∈ T, p z.1 * q z.2 := by
    refine Finset.sum_bij (s := S) (t := T)
      (f := fun z => p z.2 * q (z.1 - z.2))
      (g := fun z => p z.1 * q z.2)
      (fun z _ => (z.2, z.1 - z.2)) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hz
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have hjle : z.2 ≤ z.1 := by omega
      constructor
      · exact ⟨by omega, by omega⟩
      · omega
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hz₁ hz₂
      have hsecond : z₁.2 = z₂.2 := congrArg Prod.fst heq
      have hfirst : z₁.1 - z₁.2 = z₂.1 - z₂.2 := congrArg Prod.snd heq
      have h₁ : z₁.2 ≤ z₁.1 := by omega
      have h₂ : z₂.2 ≤ z₂.1 := by omega
      apply Sigma.ext
      · omega
      · exact hsecond ▸ HEq.rfl
    · intro z hz
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
      rcases hz with ⟨⟨hj, hk⟩, hsum⟩
      refine ⟨⟨z.1 + z.2, z.1⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma, Finset.mem_range]
        omega
      · ext <;> simp
    · intro z hz
      rfl
  calc
    _ = ∑ z ∈ T, p z.1 * q z.2 := hsum.trans hbij
    _ ≤ ∑ z ∈ (Finset.range N ×ˢ Finset.range N), p z.1 * q z.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz => (Finset.mem_filter.mp hz).1)
      intro z hz hnot
      positivity
    _ = (∑ j ∈ Finset.range N, p j) * ∑ k ∈ Finset.range N, q k := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
/-- Starting the observation grid at a deterministic time does not change the
unit-band occupation comparison.  The first entrance may depend on the state
at that starting time, while each subsequent increment has the same law. -/
theorem subordinator_shifted_finite_grid_band_occupation_sum_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (s δ : ℝ≥0) (N : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.range N,
      P {ω | η (s + δ * (i : ℝ≥0)) ω ∈ Set.Icc r (r + 1)} ≤
    ∑ k ∈ Finset.range N,
      P {ω | η (δ * (k : ℝ≥0)) ω ∈ Set.Icc (0 : ℝ) 1} := by
  let times : ℕ → ℝ≥0 := fun k => s + δ * (k : ℝ≥0)
  let p : ℕ → ℝ≥0∞ := fun j =>
    P {ω | (∀ k ∈ Finset.range j, η (times k) ω < r) ∧
      r ≤ η (times j) ω}
  let q : ℕ → ℝ≥0∞ := fun k =>
    P {ω | η (δ * (k : ℝ≥0)) ω ∈ Set.Icc (0 : ℝ) 1}
  have htimes : Monotone times := by
    intro m n hmn
    dsimp [times]
    gcongr
  have hmass : ∑ j ∈ Finset.range N, p j ≤ 1 := by
    simpa [p] using finite_grid_firstEntrance_probability_sum_le_one
      P η ν hη times r (Finset.range N)
  have hvisit :
      ∑ i ∈ Finset.range N,
        P {ω | η (times i) ω ∈ Set.Icc r (r + 1)} ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        p j * q (i - j) := by
    apply Finset.sum_le_sum
    intro i hi
    have hji : ∀ j ∈ Finset.range (i + 1), j ≤ i := by
      intro j hj
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hfactor : ∀ j ∈ Finset.range (i + 1),
        P ({ω | (∀ k ∈ Finset.range j, η (times k) ω < r) ∧
            r ≤ η (times j) ω} ∩
          {ω | η (times i) ω - η (times j) ω ∈ Set.Icc (0 : ℝ) 1}) =
        p j * q (i - j) := by
      intro j hj
      let dt : ℝ≥0 := δ * ((i - j : ℕ) : ℝ≥0)
      have htime : times j + dt = times i := by
        dsimp [times, dt]
        have hnat : (j : ℝ≥0) + ((i - j : ℕ) : ℝ≥0) = (i : ℝ≥0) := by
          exact_mod_cast (Nat.add_sub_of_le (hji j hj))
        calc
          s + δ * (j : ℝ≥0) + δ * ((i - j : ℕ) : ℝ≥0) =
              s + (δ * (j : ℝ≥0) + δ * ((i - j : ℕ) : ℝ≥0)) := by rw [add_assoc]
          _ = s + δ * ((j : ℝ≥0) + ((i - j : ℕ) : ℝ≥0)) := by rw [← mul_add]
          _ = s + δ * (i : ℝ≥0) := by rw [hnat]
      have hfac := finite_grid_firstEntrance_future_event_factor
        P η ν hη times htimes j dt r (Set.Icc (0 : ℝ) 1) measurableSet_Icc
      have hstat := subordinator_future_increment_event_prob_eq_state_event
        P η ν hη (times j) dt (Set.Icc (0 : ℝ) 1) measurableSet_Icc
      have hfac' := hfac.trans (congrArg (fun z => P
        {ω | (∀ k ∈ Finset.range j, η (times k) ω < r) ∧
          r ≤ η (times j) ω} * z) hstat)
      rw [htime] at hfac'
      simpa [p, q, dt, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hfac'
    have hcover :
        {ω | η (times i) ω ∈ Set.Icc r (r + 1)} ≤ᵐ[P]
          ⋃ j ∈ Finset.range (i + 1),
            {ω | (∀ k ∈ Finset.range j, η (times k) ω < r) ∧
              r ≤ η (times j) ω} ∩
              {ω | η (times i) ω - η (times j) ω ∈ Set.Icc (0 : ℝ) 1} := by
      filter_upwards [hη.2.1] with ω hω
      rcases hω with ⟨_, hmono, _⟩
      intro hband
      obtain ⟨j, hj, hbefore, hcross, hinc⟩ :=
        finite_grid_band_visit_subset_entrance_future
          (fun t => η t ω) times htimes hmono i r hband
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,
        ⟨⟨hbefore, hcross⟩, hinc⟩⟩⟩
    have hbound := finite_grid_visit_prob_le_entrance_sum_ae
      P i _ (fun j => {ω | (∀ k ∈ Finset.range j, η (times k) ω < r) ∧
        r ≤ η (times j) ω})
      (fun j k => {ω | η (times k) ω - η (times j) ω ∈ Set.Icc (0 : ℝ) 1})
      q hcover hfactor
    simpa [times, p] using hbound
  have hconv := finite_triangular_convolution_le_product N p q
  have hprod :
      (∑ j ∈ Finset.range N, p j) * ∑ k ∈ Finset.range N, q k ≤
        ∑ k ∈ Finset.range N, q k := by
    calc
      _ ≤ 1 * ∑ k ∈ Finset.range N, q k :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := one_mul _
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        p j * q (i - j) := by simpa [times] using hvisit
    _ ≤ (∑ j ∈ Finset.range N, p j) * ∑ k ∈ Finset.range N, q k := hconv
    _ ≤ ∑ k ∈ Finset.range N, q k := hprod
    _ = _ := by simp [q]
/-- The shifted finite-grid occupation comparison also holds for ordinary
real-valued probabilities. -/
theorem subordinator_shifted_finite_grid_band_occupation_sum_toReal_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (s δ : ℝ≥0) (N : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.range N,
      (P {ω | η (s + δ * (i : ℝ≥0)) ω ∈ Set.Icc r (r + 1)}).toReal ≤
    ∑ k ∈ Finset.range N,
      (P {ω | η (δ * (k : ℝ≥0)) ω ∈ Set.Icc (0 : ℝ) 1}).toReal := by
  have hfinite (A : Set Ω) : P A ≠ ∞ := by
    apply ne_of_lt
    calc
      P A ≤ P Set.univ := measure_mono (Set.subset_univ A)
      _ = 1 := hη.1.measure_univ
      _ < ∞ := ENNReal.one_lt_top
  have hleft :
      (∑ i ∈ Finset.range N,
        P {ω | η (s + δ * (i : ℝ≥0)) ω ∈ Set.Icc r (r + 1)}) ≠ ∞ :=
    ENNReal.sum_ne_top.2 (by
      intro i hi
      exact hfinite _)
  have hright :
      (∑ k ∈ Finset.range N,
        P {ω | η (δ * (k : ℝ≥0)) ω ∈ Set.Icc (0 : ℝ) 1}) ≠ ∞ :=
    ENNReal.sum_ne_top.2 (by
      intro k hk
      exact hfinite _)
  rw [← ENNReal.toReal_sum (fun i hi => hfinite _)]
  rw [← ENNReal.toReal_sum (fun k hk => hfinite _)]
  exact ENNReal.toReal_mono hright
    (subordinator_shifted_finite_grid_band_occupation_sum_le P η ν hη s δ N r)

/-- For a subordinator, integrating the shifted-grid comparison over one
mesh cell bounds its finite-horizon band occupation by the initial unit-band
potential plus one mesh-cell error. -/
theorem subordinator_shifted_band_intervalIntegral_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (δ : ℝ≥0) (N : ℕ) (r : ℝ) :
    ∫ t in (0 : ℝ)..((δ : ℝ) * ((N + 1 : ℕ) : ℝ)),
      (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal ≤
    (δ : ℝ) * (P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1}).toReal +
      ∫ t in (0 : ℝ)..((δ : ℝ) * (N : ℝ)),
        (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal := by
  let f : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal
  let g : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal
  have hganti' : Antitone g := by
    exact subordinator_initial_unit_band_probability_toReal_antitone P η ν hη
  have hfmeas : Measurable f := by
    dsimp [f]
    exact (subordinator_closed_band_probability_toReal_measurable P η ν hη r).comp
      measurable_real_toNNReal
  have hgmeas : Measurable g := by
    dsimp [g]
    simpa [Function.comp_def, zero_add] using
      (subordinator_closed_band_probability_toReal_measurable P η ν hη 0).comp
        measurable_real_toNNReal
  have hbound (A : Set ℝ) (t : ℝ) :
      (P {ω | η (Real.toNNReal t) ω ∈ A}).toReal ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact ENNReal.toReal_nonneg
    · have hprob : P {ω | η (Real.toNNReal t) ω ∈ A} ≤ 1 := by
        calc
          P {ω | η (Real.toNNReal t) ω ∈ A} ≤ P Set.univ :=
            measure_mono (Set.subset_univ _)
          _ = 1 := hη.1.measure_univ
      exact ENNReal.toReal_mono (ne_of_lt ENNReal.one_lt_top) hprob
  have hfbound : ∀ t, ‖f t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs]
    have ht := hbound (Set.Icc r (r + 1)) t
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hgbound : ∀ t, ‖g t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs]
    have ht := hbound (Set.Icc (0 : ℝ) 1) t
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hf : ∀ i < N + 1,
      IntervalIntegrable f volume ((δ : ℝ) * (i : ℝ))
        ((δ : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    exact intervalIntegrable_of_measurable_bounded f _ _ 1
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ i) δ.coe_nonneg)
      hfmeas hfbound
  have hfshift : ∀ i < N + 1,
      IntervalIntegrable (fun s => f (s + (δ : ℝ) * (i : ℝ))) volume 0 δ := by
    intro i hi
    apply intervalIntegrable_of_measurable_bounded
      (fun s => f (s + (δ : ℝ) * (i : ℝ))) 0 δ 1 δ.coe_nonneg
    · exact hfmeas.comp (measurable_id.add measurable_const)
    · exact fun s => hfbound _
  have hfsum : IntervalIntegrable
      (fun s => ∑ i ∈ Finset.range (N + 1), f (s + (δ : ℝ) * (i : ℝ)))
      volume 0 δ := by
    apply intervalIntegrable_of_measurable_bounded _ 0 δ ((N + 1 : ℕ) : ℝ)
      δ.coe_nonneg
    · apply Finset.measurable_sum
      intro i hi
      exact hfmeas.comp (measurable_id.add measurable_const)
    · intro s
      rw [Real.norm_eq_abs]
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range (N + 1), f (s + (δ : ℝ) * (i : ℝ)) :=
        Finset.sum_nonneg fun i hi => (hbound (Set.Icc r (r + 1)) _).1
      have hsumle :
          ∑ i ∈ Finset.range (N + 1), f (s + (δ : ℝ) * (i : ℝ)) ≤ (N + 1 : ℕ) := by
        calc
          _ ≤ ∑ i ∈ Finset.range (N + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun i hi => (hbound (Set.Icc r (r + 1)) _).2
          _ = (N + 1 : ℕ) := by simp
      exact abs_le.mpr ⟨by linarith, by exact_mod_cast hsumle⟩
  have hg : ∀ i < N,
      IntervalIntegrable g volume ((δ : ℝ) * (i : ℝ))
        ((δ : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    exact intervalIntegrable_of_measurable_bounded g _ _ 1
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ i) δ.coe_nonneg)
      hgmeas hgbound
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) (δ : ℝ),
      ∑ i ∈ Finset.range (N + 1), f (s + (δ : ℝ) * (i : ℝ)) ≤
        ∑ i ∈ Finset.range (N + 1), g ((δ : ℝ) * (i : ℝ)) := by
    intro s hs
    let sn : ℝ≥0 := Real.toNNReal s
    have hmul (i : ℕ) :
        Real.toNNReal ((δ : ℝ) * (i : ℝ)) = δ * (i : ℝ≥0) := by
      change Real.toNNReal ((↑(δ * (i : ℝ≥0)) : ℝ)) = δ * (i : ℝ≥0)
      exact Real.toNNReal_coe
    have htime (i : ℕ) :
        Real.toNNReal (s + (δ : ℝ) * (i : ℝ)) = sn + δ * (i : ℝ≥0) := by
      rw [Real.toNNReal_add hs.1 (mul_nonneg δ.coe_nonneg (by positivity))]
      rw [hmul]
    have hgrid := subordinator_shifted_finite_grid_band_occupation_sum_toReal_le
      P η ν hη sn δ (N + 1) r
    simpa [f, g, htime, hmul, zero_add] using hgrid
  have hfinal := intervalIntegral_shifted_occupation_le f g (δ : ℝ) N
    δ.coe_nonneg hganti' hf hfshift hfsum hg hpoint
  simpa [f, g] using hfinal



end LISPowerLaw.Proofs.Lemma25

end
