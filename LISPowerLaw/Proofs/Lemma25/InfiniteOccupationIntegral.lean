module

public import LISPowerLaw.Proofs.Lemma25.FiniteEntranceOccupation
public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- On an arbitrary finite horizon, the shifted band occupation is bounded
by the initial unit-band occupation up to any prescribed positive error.
The error is removed by refining the mesh while keeping the endpoint fixed. -/
theorem subordinator_shifted_band_intervalIntegral_bound_epsilon
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (T ε r : ℝ)
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∫ t in (0 : ℝ)..T,
      (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal ≤
    ε * (P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1}).toReal +
      ∫ t in (0 : ℝ)..T,
        (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal := by
  let f : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal
  let g : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (T / ε)
  have hNpos : 0 < (N + 1 : ℕ) := by omega
  have hmesh : T / ((N + 1 : ℕ) : ℝ) < ε := by
    apply (div_lt_iff₀ (by exact_mod_cast hNpos)).2
    have hn : T / ε < ((N + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    have hn' : T < ε * ((N + 1 : ℕ) : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hn
    nlinarith
  let δ : ℝ≥0 := ⟨T / ((N + 1 : ℕ) : ℝ), div_nonneg hT (by positivity)⟩
  have hδ : (δ : ℝ) = T / ((N + 1 : ℕ) : ℝ) := rfl
  have hend : (δ : ℝ) * ((N + 1 : ℕ) : ℝ) = T := by
    rw [hδ]
    field_simp
  have hshort : (δ : ℝ) * (N : ℝ) ≤ T := by
    rw [hδ]
    have hle : (N : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.le_succ N
    have hfrac : (N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 hle
    calc
      T / ((N + 1 : ℕ) : ℝ) * (N : ℝ) =
          T * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) := by ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hfrac hT
      _ = T := mul_one T
  have hgi : IntervalIntegrable g volume 0 T := by
    dsimp [g]
    simpa using subordinator_closed_band_probability_toReal_intervalIntegrable
      P η ν hη 0 0 T hT
  have hg_nonneg : ∀ t, 0 ≤ g t := by
    intro t
    dsimp [g]
    exact ENNReal.toReal_nonneg
  have hshortint :
      ∫ t in (0 : ℝ)..((δ : ℝ) * (N : ℝ)), g t ≤ ∫ t in (0 : ℝ)..T, g t :=
    intervalIntegral.integral_mono_interval (by norm_num) (by positivity) hshort
      (ae_restrict_of_ae (ae_of_all volume hg_nonneg)) hgi
  have hbound := subordinator_shifted_band_intervalIntegral_bound
    P η ν hη δ N r
  have hgzero : g 0 ≤ 1 := by
    have hprob : P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1} ≤ 1 := by
      calc
        _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := hη.1.measure_univ
    have hprob' : P {ω | η (Real.toNNReal 0) ω ∈ Set.Icc (0 : ℝ) 1} ≤ 1 := by
      simpa using hprob
    simpa [g] using ENNReal.toReal_mono (ne_of_lt ENNReal.one_lt_top) hprob'
  calc
    _ = ∫ t in (0 : ℝ)..((δ : ℝ) * ((N + 1 : ℕ) : ℝ)), f t := by
      rw [hend]
    _ ≤ (δ : ℝ) * g 0 + ∫ t in (0 : ℝ)..((δ : ℝ) * (N : ℝ)), g t := by
      simpa [f, g] using hbound
    _ ≤ ε * (P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1}).toReal +
          ∫ t in (0 : ℝ)..T, g t := by
      apply add_le_add
      · have hcoef : (δ : ℝ) ≤ ε := by rw [hδ]; exact hmesh.le
        have hprob0 : (P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1}).toReal = g 0 := by
          simp [g]
        rw [hprob0]
        exact mul_le_mul_of_nonneg_right hcoef (hg_nonneg 0)
      · exact hshortint
    _ = _ := by rfl

/-- Exact finite-horizon occupation domination follows by letting the mesh
error tend to zero. -/
theorem subordinator_shifted_band_intervalIntegral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (T r : ℝ) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T,
      (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal ≤
      ∫ t in (0 : ℝ)..T,
        (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' := subordinator_shifted_band_intervalIntegral_bound_epsilon
    P η ν hη T ε r hT hε
  have hprob :
      (P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1}).toReal ≤ 1 := by
    have hmeasure : P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1} ≤ 1 := by
      calc
        _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := hη.1.measure_univ
    exact ENNReal.toReal_mono (ne_of_lt ENNReal.one_lt_top) hmeasure
  have hterm :
      ε * (P {ω | η 0 ω ∈ Set.Icc (0 : ℝ) 1}).toReal ≤ ε := by
    calc
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hprob hε.le
      _ = ε := mul_one ε
  linarith

/-- If the initial unit-band potential is finite, the finite-horizon shift
comparison extends to the full infinite-horizon potential. -/
theorem subordinator_shifted_band_integral_Ioi_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (r : ℝ)
    (hgi : IntegrableOn
      (fun t : ℝ => (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal)
      (Set.Ioi 0) volume) :
    ∫ t in Set.Ioi (0 : ℝ),
      (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal ∂volume ≤
    ∫ t in Set.Ioi (0 : ℝ),
      (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal ∂volume := by
  let f : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc r (r + 1)}).toReal
  let g : ℝ → ℝ := fun t =>
    (P {ω | η (Real.toNNReal t) ω ∈ Set.Icc (0 : ℝ) 1}).toReal
  have hfmeas : Measurable f := by
    dsimp [f]
    exact (subordinator_closed_band_probability_toReal_measurable P η ν hη r).comp
      measurable_real_toNNReal
  have hgmeas : Measurable g := by
    dsimp [g]
    simpa [Function.comp_def, zero_add] using
      (subordinator_closed_band_probability_toReal_measurable P η ν hη 0).comp
        measurable_real_toNNReal
  have hfnonneg : ∀ t, 0 ≤ f t := by
    intro t
    dsimp [f]
    exact ENNReal.toReal_nonneg
  have hgnonneg : ∀ t, 0 ≤ g t := by
    intro t
    dsimp [g]
    exact ENNReal.toReal_nonneg
  have hfint : ∀ n : ℕ, IntervalIntegrable f volume 0 (n : ℝ) := by
    intro n
    apply intervalIntegrable_of_measurable_bounded f 0 (n : ℝ) 1
      (by positivity)
    · exact hfmeas
    · intro t
      rw [Real.norm_eq_abs]
      have hprob : f t ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [f]
        constructor
        · exact ENNReal.toReal_nonneg
        · apply ENNReal.toReal_mono (ne_of_lt ENNReal.one_lt_top)
          calc
            _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := hη.1.measure_univ
      exact abs_le.mpr ⟨by linarith [hprob.1], hprob.2⟩
  have hbound : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..(n : ℝ), ‖f t‖) ≤ ∫ t in Set.Ioi (0 : ℝ), g t ∂volume := by
    intro n
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hfinite := subordinator_shifted_band_intervalIntegral_le
      P η ν hη (n : ℝ) r hn
    have hnorm : ∫ t in (0 : ℝ)..(n : ℝ), ‖f t‖ =
        ∫ t in (0 : ℝ)..(n : ℝ), f t := by
      apply intervalIntegral.integral_congr_ae
      exact Eventually.of_forall fun t ht => Real.norm_of_nonneg (hfnonneg t)
    rw [hnorm]
    calc
      _ ≤ ∫ t in (0 : ℝ)..(n : ℝ), g t := by simpa [f, g] using hfinite
      _ = ∫ t in Set.Ioc (0 : ℝ) (n : ℝ), g t ∂volume :=
        intervalIntegral.integral_of_le hn
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), g t ∂volume := by
        apply setIntegral_mono_set hgi
          (ae_restrict_of_ae (ae_of_all volume hgnonneg))
        exact Eventually.of_forall fun t ht => ht.1
  have hfIoi : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (f := f) (μ := volume) (b := fun n : ℕ => (n : ℝ))
      (l := atTop) (∫ t in Set.Ioi (0 : ℝ), g t ∂volume) (0 : ℝ)
    · intro n
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (f := f) (μ := volume) (a := (0 : ℝ)) (b := (n : ℝ))
        (by positivity)).mp (hfint n)
    · exact tendsto_natCast_atTop_atTop
    · exact Filter.Eventually.of_forall hbound
  have hftend := intervalIntegral_tendsto_integral_Ioi
    (f := f) (μ := volume) 0 hfIoi tendsto_natCast_atTop_atTop
  have hgtend := intervalIntegral_tendsto_integral_Ioi
    (f := g) (μ := volume) 0 hgi tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto hftend hgtend
  exact Filter.Eventually.of_forall fun n => by
    have hn : 0 ≤ (n : ℝ) := by positivity
    simpa [f, g] using
      subordinator_shifted_band_intervalIntegral_le P η ν hη (n : ℝ) r hn


end LISPowerLaw.Proofs.Lemma25

end
