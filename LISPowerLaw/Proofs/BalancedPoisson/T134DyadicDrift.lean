module

public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicLimit

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- Once the full Lévy exponential term is balanced by the band mass, the
remaining band correction makes the total Poisson drift nonpositive. -/
theorem levy_exponentialDrift_nonpos_of_bandBalance
    (κ γ p : ℝ)
    (hκ : 0 ≤ κ) (hγ : γ < 0) (hp : p < 1)
    (B : Set (Set.Ioi (0 : ℝ))) (hB : MeasurableSet B)
    (hBfinite : levyMeasureTagged B < ⊤)
    (hBexp : IntegrableOn (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)))
      B levyMeasureTagged)
    (hbalance : ∫ x, (Real.exp (κ * (x : ℝ)) - 1)
      ∂levyMeasureTagged =
        (1 - Real.exp γ) * (1 - p) * (levyMeasureTagged B).toReal) :
    ∫ x, (Real.exp (κ * (x : ℝ)) - 1) ∂levyMeasureTagged -
      (1 - Real.exp γ) * (1 - p) *
        ∫ x in B, Real.exp (κ * (x : ℝ)) ∂levyMeasureTagged ≤ 0 := by
  have hconst : IntegrableOn (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ))
      B levyMeasureTagged :=
    integrableOn_const (C := (1 : ℝ)) (μ := levyMeasureTagged) (s := B)
      hBfinite.ne (by simp)
  have hone : ∫ x in B, (1 : ℝ) ∂levyMeasureTagged =
      (levyMeasureTagged B).toReal := by
    rw [integral_const, smul_eq_mul]
    simp [Measure.real_def]
  have hbandNonpos := setIntegral_one_sub_exp_nonpos
    levyMeasureTagged B hB hκ
  have hcoef : 0 ≤ (1 - Real.exp γ) * (1 - p) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr hγ.le)
    · exact sub_nonneg.mpr hp.le
  have hrewrite :
      ∫ x, (Real.exp (κ * (x : ℝ)) - 1) ∂levyMeasureTagged -
        (1 - Real.exp γ) * (1 - p) *
          ∫ x in B, Real.exp (κ * (x : ℝ)) ∂levyMeasureTagged =
      (1 - Real.exp γ) * (1 - p) *
        ∫ x in B, (1 - Real.exp (κ * (x : ℝ))) ∂levyMeasureTagged := by
    rw [hbalance, integral_sub hconst hBexp, hone]
    ring
  rw [hrewrite]
  exact mul_nonpos_of_nonneg_of_nonpos hcoef hbandNonpos

/-- The density estimate for the tagged Lévy measure implies integrability
of every exponential difference below the critical rate. -/
theorem integrable_exp_sub_levyMeasureTagged
    (a : ℝ) (ha : a < 1 / 2) :
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (a * (x : ℝ)) - 1) levyMeasureTagged := by
  let density : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  have hbase : Integrable
      (fun x : Set.Ioi (0 : ℝ) =>
        (Real.exp (a * (x : ℝ)) - 1) * density x)
      (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
    have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
      (LISPowerLaw.Proofs.Analytic.integrableOn_exp_mul_levyDensity a ha)
    simpa [IntegrableOn, density, Function.comp_def] using h
  have hfinite : ∀ᵐ x : Set.Ioi (0 : ℝ) ∂
      volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ),
      ENNReal.ofReal (density x) < ⊤ := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change Integrable (fun x : Set.Ioi (0 : ℝ) =>
    Real.exp (a * (x : ℝ)) - 1)
    ((volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).withDensity
      (fun x => ENNReal.ofReal (density x)))
  rw [integrable_withDensity_iff_integrable_smul'
    (by fun_prop : Measurable (fun x : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (density x))) hfinite]
  convert hbase using 1
  ext x
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- T116 and S41 identify the full Lévy exponential integral with the
closed-band correction mass, once its integrability is established. -/
theorem kappaStar_fullLevyExpIntegral_eq_bandRate
    (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged) :
    ∫ x, (Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
      ∂levyMeasureTagged =
      (1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
        (levyMeasureTagged {x : Set.Ioi (0 : ℝ) |
          -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}).toReal := by
  have hfull : Integrable
      (fun x : Set.Ioi (0 : ℝ) =>
        Real.exp (kappaStar p γ r * (x : ℝ)) - 1) levyMeasureTagged :=
    integrable_exp_sub_levyMeasureTagged (kappaStar p γ r)
      (kappaStar_spec p γ r).choose.2
  let q : Set.Ioi (-(1 / 2 : ℝ)) :=
    ⟨-kappaStar p γ r,
      neg_lt_neg ((kappaStar_spec p γ r).choose.2)⟩
  have hneg : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (kappaStar p γ r * (x : ℝ))) levyMeasureTagged := by
    apply hfull.neg.congr
    filter_upwards with x
    change -(Real.exp (kappaStar p γ r * (x : ℝ)) - 1) =
      1 - Real.exp (kappaStar p γ r * (x : ℝ))
    ring
  have hnegEq : ∫ x, (1 - Real.exp (kappaStar p γ r * (x : ℝ)))
      ∂levyMeasureTagged =
      -∫ x, (Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
        ∂levyMeasureTagged := by
    calc
      _ = ∫ x, -(Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
            ∂levyMeasureTagged := by congr 1; funext x; ring
      _ = _ := MeasureTheory.integral_neg
        (fun x : Set.Ioi (0 : ℝ) =>
          Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
  have hphi := h116 q
  have hphi' : PhiGamma q = ∫ x,
      (1 - Real.exp (kappaStar p γ r * (x : ℝ)))
        ∂levyMeasureTagged := by
    simpa [q] using hphi
  have hfullEq : ∫ x, (Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
      ∂levyMeasureTagged = -PhiGamma q := by
    calc
      _ = -∫ x, (1 - Real.exp (kappaStar p γ r * (x : ℝ)))
            ∂levyMeasureTagged := by linear_combination hnegEq
      _ = -PhiGamma q := by rw [← hphi']
  rw [hfullEq, kappaStar_phiGamma_eq_neg_bandMass p γ r]
  ring

/-- The S41 balance makes the exponential Lévy drift nonpositive on the
closed balanced band. -/
theorem kappaStar_levy_exponentialDrift_nonpos
    (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged) :
    ∫ x, (Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
        ∂levyMeasureTagged -
      (1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
        ∫ x in {x : Set.Ioi (0 : ℝ) |
          -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))},
          Real.exp (kappaStar p γ r * (x : ℝ)) ∂levyMeasureTagged ≤ 0 := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hBfinite : levyMeasureTagged B < ⊤ := by
    rw [levyMeasureTagged_band]
    exact ENNReal.ofReal_lt_top
  have hκ0 : 0 ≤ kappaStar p γ r := le_of_lt (kappaStar_spec p γ r).choose.1
  have hκhalf : kappaStar p γ r < 1 / 2 := (kappaStar_spec p γ r).choose.2
  have hglobal := integrable_exp_sub_levyMeasureTagged
    (kappaStar p γ r) hκhalf
  have hdiff : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) =>
        Real.exp (kappaStar p γ r * (x : ℝ)) - 1) B levyMeasureTagged := by
    change Integrable _ (levyMeasureTagged.restrict B)
    exact hglobal.mono_measure Measure.restrict_le_self
  have hconst : IntegrableOn (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ))
      B levyMeasureTagged :=
    integrableOn_const (C := (1 : ℝ)) (μ := levyMeasureTagged) (s := B)
      hBfinite.ne (by simp)
  have hBexp : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (kappaStar p γ r * (x : ℝ)))
      B levyMeasureTagged := by
    convert hdiff.add hconst using 1
    ext x
    change Real.exp (kappaStar p γ r * (x : ℝ)) =
      (Real.exp (kappaStar p γ r * (x : ℝ)) - 1) + 1
    ring
  have hbalance := kappaStar_fullLevyExpIntegral_eq_bandRate p γ r h116
  exact levy_exponentialDrift_nonpos_of_bandBalance
    (kappaStar p γ r) (γ : ℝ) (p : ℝ) hκ0 γ.2 p.2.2 B hB hBfinite hBexp
    (by simpa [B] using hbalance)

noncomputable def t134MarkedBandCorrection (B : Set (Set.Ioi (0 : ℝ)))
    (γ : ℝ) (y : Set.Ioi (0 : ℝ) × Sign) : ℝ := by
  classical
  exact if y.1 ∈ B ∧ y.2 = Sign.minus then γ else 0

/-- The T125 exponent integrability follows by splitting off the base Lévy
exponential difference and a finite-band correction. -/
theorem integrable_exp_markedBand_sub
    (p : I) (κ γ : ℝ) (B : Set (Set.Ioi (0 : ℝ)))
    (hκ : κ < 1 / 2) (hB : MeasurableSet B)
    (hBexp : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ))) B levyMeasureTagged) :
    Integrable (fun y : Set.Ioi (0 : ℝ) × Sign =>
      Real.exp (κ * (y.1 : ℝ) + t134MarkedBandCorrection B γ y) - 1)
      (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)) := by
  classical
  let H : Set.Ioi (0 : ℝ) × Sign → ℝ := fun y =>
    Real.exp (κ * (y.1 : ℝ) + t134MarkedBandCorrection B γ y) - 1
  have hglobal := integrable_exp_sub_levyMeasureTagged κ hκ
  have hcor : Integrable (B.indicator
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)))) levyMeasureTagged :=
    hBexp.integrable_indicator hB
  have hminus : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (κ * (x : ℝ) + if x ∈ B then γ else 0) - 1)
      levyMeasureTagged := by
    have hsum := hglobal.add (hcor.const_mul (Real.exp γ - 1))
    apply hsum.congr
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [Set.indicator, hx, Real.exp_add]
      ring
    · simp [Set.indicator, hx]
  have hplus : Integrable (fun x : Set.Ioi (0 : ℝ) => H (x, Sign.plus))
      levyMeasureTagged := by
    apply hglobal.congr
    filter_upwards with x
    simp [H, t134MarkedBandCorrection]
  have hminus' : Integrable (fun x : Set.Ioi (0 : ℝ) => H (x, Sign.minus))
      levyMeasureTagged := by
    apply hminus.congr
    filter_upwards with x
    simp [H, t134MarkedBandCorrection]
  have hcond : MeasurableSet {y : Set.Ioi (0 : ℝ) × Sign |
      y.1 ∈ B ∧ y.2 = Sign.minus} := by
    exact (hB.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hterm : Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
      t134MarkedBandCorrection B γ y) := by
    change Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
      if y.1 ∈ B ∧ y.2 = Sign.minus then γ else 0)
    exact Measurable.ite hcond measurable_const measurable_const
  have hmeas : Measurable H := by
    dsimp [H]
    fun_prop
  have hfirst : ∀ᵐ x ∂levyMeasureTagged,
      Integrable (fun sg : Sign => H (x, sg))
        (bernoulliMeasure Sign.plus Sign.minus p) := by
    filter_upwards with x
    exact integrable_bernoulliMeasure Sign.plus Sign.minus p (fun sg => H (x, sg))
  have hsecond : Integrable
      (fun x : Set.Ioi (0 : ℝ) =>
        ∫ sg : Sign, ‖H (x, sg)‖
          ∂bernoulliMeasure Sign.plus Sign.minus p) levyMeasureTagged := by
    have hpNorm : Integrable
        (fun x : Set.Ioi (0 : ℝ) => ‖H (x, Sign.plus)‖) levyMeasureTagged :=
      hplus.norm
    have hmNorm : Integrable
        (fun x : Set.Ioi (0 : ℝ) => ‖H (x, Sign.minus)‖) levyMeasureTagged :=
      hminus'.norm
    have hsum := (hpNorm.const_mul (p : ℝ)).add
      (hmNorm.const_mul (1 - (p : ℝ)))
    apply hsum.congr
    filter_upwards with x
    rw [integral_bernoulliMeasure]
    rfl
  exact (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨hfirst, hsecond⟩

/-- Fubini and the two-atom Bernoulli law turn the marked exponential
integral into the Lévy drift plus its closed-band correction. -/
theorem integral_exp_markedBand_sub_eq_drift
    (p : I) (κ γ : ℝ) (B : Set (Set.Ioi (0 : ℝ)))
    (hκ : κ < 1 / 2) (hB : MeasurableSet B)
    (hBexp : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ))) B levyMeasureTagged) :
    ∫ y : Set.Ioi (0 : ℝ) × Sign,
      (Real.exp (κ * (y.1 : ℝ) + t134MarkedBandCorrection B γ y) - 1)
      ∂(levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)) =
      ∫ x, (Real.exp (κ * (x : ℝ)) - 1) ∂levyMeasureTagged +
        (1 - (p : ℝ)) * (Real.exp γ - 1) *
          ∫ x in B, Real.exp (κ * (x : ℝ)) ∂levyMeasureTagged := by
  classical
  have hInt := integrable_exp_markedBand_sub p κ γ B hκ hB hBexp
  have hglobal := integrable_exp_sub_levyMeasureTagged κ hκ
  have hcor : Integrable (B.indicator
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)))) levyMeasureTagged :=
    hBexp.integrable_indicator hB
  have hinner : ∀ x : Set.Ioi (0 : ℝ),
      ∫ sg : Sign,
        (Real.exp (κ * (x : ℝ) +
          t134MarkedBandCorrection B γ (x, sg)) - 1)
        ∂bernoulliMeasure Sign.plus Sign.minus p =
        (Real.exp (κ * (x : ℝ)) - 1) +
          (1 - (p : ℝ)) * (Real.exp γ - 1) *
            (B.indicator (fun z : Set.Ioi (0 : ℝ) =>
              Real.exp (κ * (z : ℝ))) x) := by
    intro x
    rw [integral_bernoulliMeasure]
    by_cases hx : x ∈ B
    · simp [t134MarkedBandCorrection, hx, Real.exp_add, smul_eq_mul]
      ring
    · simp [t134MarkedBandCorrection, hx, smul_eq_mul]
      ring
  rw [integral_prod
    (fun y : Set.Ioi (0 : ℝ) × Sign =>
      Real.exp (κ * (y.1 : ℝ) + t134MarkedBandCorrection B γ y) - 1) hInt]
  calc
    ∫ x, (∫ sg : Sign,
        (Real.exp (κ * (x : ℝ) +
          t134MarkedBandCorrection B γ (x, sg)) - 1)
        ∂bernoulliMeasure Sign.plus Sign.minus p) ∂levyMeasureTagged =
      ∫ x, ((Real.exp (κ * (x : ℝ)) - 1) +
          (1 - (p : ℝ)) * (Real.exp γ - 1) *
            (B.indicator (fun z : Set.Ioi (0 : ℝ) =>
              Real.exp (κ * (z : ℝ))) x)) ∂levyMeasureTagged := by
        apply integral_congr_ae
        filter_upwards with x
        exact hinner x
    _ = (∫ x, (Real.exp (κ * (x : ℝ)) - 1) ∂levyMeasureTagged) +
        (1 - (p : ℝ)) * (Real.exp γ - 1) *
          ∫ x, B.indicator (fun z : Set.Ioi (0 : ℝ) =>
            Real.exp (κ * (z : ℝ))) x ∂levyMeasureTagged := by
        rw [integral_add hglobal (hcor.const_mul
          ((1 - (p : ℝ)) * (Real.exp γ - 1)))]
        rw [integral_const_mul]
    _ = ∫ x, (Real.exp (κ * (x : ℝ)) - 1) ∂levyMeasureTagged +
        (1 - (p : ℝ)) * (Real.exp γ - 1) *
          ∫ x in B, Real.exp (κ * (x : ℝ)) ∂levyMeasureTagged := by
        rw [integral_indicator hB]

/-- At the S41 optimizing value, the marked-jump exponential rate appearing
in T125 is nonpositive. -/
theorem kappaStar_markedExpIntegral_nonpos
    (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged) :
    ∫ y : Set.Ioi (0 : ℝ) × Sign,
      (Real.exp (kappaStar p γ r * (y.1 : ℝ) +
        t134MarkedBandCorrection
          {x : Set.Ioi (0 : ℝ) |
            -Real.log (r : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
          (γ : ℝ) y) - 1)
      ∂(levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus ⟨p, p.2.1.le, p.2.2.le⟩)) ≤ 0 := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hκhalf : kappaStar p γ r < 1 / 2 := (kappaStar_spec p γ r).choose.2
  have hglobal := integrable_exp_sub_levyMeasureTagged
    (kappaStar p γ r) hκhalf
  have hdiff : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) =>
        Real.exp (kappaStar p γ r * (x : ℝ)) - 1) B levyMeasureTagged := by
    change Integrable _ (levyMeasureTagged.restrict B)
    exact hglobal.mono_measure Measure.restrict_le_self
  have hconst : IntegrableOn (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ))
      B levyMeasureTagged :=
    integrableOn_const (C := (1 : ℝ)) (μ := levyMeasureTagged) (s := B)
      (by rw [levyMeasureTagged_band]; exact ENNReal.ofReal_ne_top) (by simp)
  have hBexp : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (kappaStar p γ r * (x : ℝ)))
      B levyMeasureTagged := by
    convert hdiff.add hconst using 1
    ext x
    change Real.exp (kappaStar p γ r * (x : ℝ)) =
      (Real.exp (kappaStar p γ r * (x : ℝ)) - 1) + 1
    ring
  have hrate := integral_exp_markedBand_sub_eq_drift
    ⟨p, p.2.1.le, p.2.2.le⟩ (kappaStar p γ r) (γ : ℝ) B hκhalf hB hBexp
  have hdrift := kappaStar_levy_exponentialDrift_nonpos p γ r h116
  have hrate' :
      ∫ y : Set.Ioi (0 : ℝ) × Sign,
        (Real.exp (kappaStar p γ r * (y.1 : ℝ) +
          t134MarkedBandCorrection B (γ : ℝ) y) - 1)
        ∂(levyMeasureTagged.prod
          (bernoulliMeasure Sign.plus Sign.minus
            ⟨p, p.2.1.le, p.2.2.le⟩)) =
        ∫ x, (Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
            ∂levyMeasureTagged +
          (1 - (p : ℝ)) * (Real.exp (γ : ℝ) - 1) *
            ∫ x in B, Real.exp (kappaStar p γ r * (x : ℝ))
              ∂levyMeasureTagged := by
    simpa [B] using hrate
  have heq :
      ∫ y : Set.Ioi (0 : ℝ) × Sign,
        (Real.exp (kappaStar p γ r * (y.1 : ℝ) +
          t134MarkedBandCorrection B (γ : ℝ) y) - 1)
        ∂(levyMeasureTagged.prod
          (bernoulliMeasure Sign.plus Sign.minus
            ⟨p, p.2.1.le, p.2.2.le⟩)) =
        ∫ x, (Real.exp (kappaStar p γ r * (x : ℝ)) - 1)
            ∂levyMeasureTagged -
          (1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
            ∫ x in B, Real.exp (kappaStar p γ r * (x : ℝ))
              ∂levyMeasureTagged := by
    rw [hrate']
    ring
  rw [heq]
  simpa [B] using hdrift

/-- T125 turns the nonpositive marked exponential rate at the S41 optimizer
into a unit moment bound for the marked-jump exponential. -/
theorem kappaStar_markedExpMoment_le_one_of_gates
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
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ)) (u : ℝ≥0)
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged)
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u}) :
    ∫ ω, Real.exp (∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u},
      kappaStar ⟨p, hp0, hp1⟩ γ r * (z.2.1 : ℝ) +
        t134MarkedBandCorrection
          {x : Set.Ioi (0 : ℝ) |
            -Real.log (r : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
          (γ : ℝ) z.2 ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) ∂P ≤ 1 := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let κ : ℝ := kappaStar ⟨p, hp0, hp1⟩ γ r
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hκ : κ < 1 / 2 := by
    dsimp [κ]
    exact (kappaStar_spec ⟨p, hp0, hp1⟩ γ r).choose.2
  have hglobal := integrable_exp_sub_levyMeasureTagged κ hκ
  have hdiff : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)) - 1)
      B levyMeasureTagged := by
    change Integrable _ (levyMeasureTagged.restrict B)
    exact hglobal.mono_measure Measure.restrict_le_self
  have hconst : IntegrableOn (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ))
      B levyMeasureTagged :=
    integrableOn_const (C := (1 : ℝ)) (μ := levyMeasureTagged) (s := B)
      (by rw [levyMeasureTagged_band]; exact ENNReal.ofReal_ne_top) (by simp)
  have hBexp : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)))
      B levyMeasureTagged := by
    convert hdiff.add hconst using 1
    ext x
    change Real.exp (κ * (x : ℝ)) =
      (Real.exp (κ * (x : ℝ)) - 1) + 1
    ring_nf
  have hfint := integrable_exp_markedBand_sub
    p κ (γ : ℝ) B hκ hB hBexp
  let f : Set.Ioi (0 : ℝ) × Sign → ℝ := fun y =>
    κ * (y.1 : ℝ) + t134MarkedBandCorrection B (γ : ℝ) y
  have hcor : Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
      t134MarkedBandCorrection B (γ : ℝ) y) := by
    classical
    let pred : Set.Ioi (0 : ℝ) × Sign → Prop :=
      fun y => y.1 ∈ B ∧ y.2 = Sign.minus
    let hdec : DecidablePred pred := fun y =>
      @instDecidableAnd (y.1 ∈ B) (y.2 = Sign.minus)
        (Classical.propDecidable _) (instDecidableEqSign y.2 Sign.minus)
    have hcond : MeasurableSet {y : Set.Ioi (0 : ℝ) × Sign |
        y.1 ∈ B ∧ y.2 = Sign.minus} := by
      exact (hB.preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd measurable_const)
    have hite : Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
        @ite ℝ (pred y) (hdec y) (γ : ℝ) 0) := by
      exact @Measurable.ite _ _ (fun _ => (γ : ℝ)) (fun _ => (0 : ℝ)) _ _
        pred hdec hcond measurable_const measurable_const
    simpa only [t134MarkedBandCorrection, pred, hdec] using hite
  have hf : Measurable f := by
    dsimp [f]
    exact (measurable_const.mul (measurable_subtypeVal.comp measurable_fst)).add hcor
  have hform := h125 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
    f hf hfint u
  have hrate := kappaStar_markedExpIntegral_nonpos
    ⟨p, hp0, hp1⟩ γ r h116
  have hrate' : ∫ y : Set.Ioi (0 : ℝ) × Sign,
      (Real.exp (f y) - 1) ∂(levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)) ≤ 0 := by
    simpa [f, κ, B] using hrate
  rw [hform.2.2]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (u : ℝ)) hrate'

/-- A pointwise exponential-integral representation transfers a unit moment
bound to the law of the represented pair. -/
theorem expPair_map_integral_le_one_of_ae_representation
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X C H : Ω → ℝ) (κ γ : ℝ)
    (hXC : AEMeasurable (fun ω => (X ω, C ω)) P)
    (hH : ∫ ω, Real.exp (H ω) ∂P ≤ 1)
    (hrep : ∀ᵐ ω ∂P, H ω = κ * X ω + γ * C ω) :
    ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂(P.map (fun ω => (X ω, C ω))) ≤ 1 := by
  calc
    _ = ∫ ω, Real.exp (κ * X ω + γ * C ω) ∂P := by
      rw [integral_map hXC ((by fun_prop) : AEStronglyMeasurable
        (fun z : ℝ × ℝ => Real.exp (κ * z.1 + γ * z.2))
        (P.map (fun ω => (X ω, C ω))))]
    _ = ∫ ω, Real.exp (H ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [hrep] with ω hω
      rw [hω]
    _ ≤ 1 := hH

/-- On a finite marked-jump window, integrating the T134 exponent is the
linear combination of its size sum and its marked-band count. -/
theorem integral_t134MarkedBand_eq_size_count
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) (u : ℝ≥0)
    (B : Set (Set.Ioi (0 : ℝ))) (hB : MeasurableSet B) (κ γ : ℝ)
    (hsize : markedJumpSum N Set.univ u ≠ ⊤)
    (hcount : N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} ≠ ⊤) :
    ∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u},
      κ * (z.2.1 : ℝ) + t134MarkedBandCorrection B γ z.2 ∂N =
      κ * (markedJumpSum N Set.univ u).toReal +
        γ * (N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus}).toReal := by
  let W : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := {z | z.1 ≤ u}
  let A : Set (Set.Ioi (0 : ℝ) × Sign) := {y | y.1 ∈ B ∧ y.2 = Sign.minus}
  let V : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := {z | z.2 ∈ A}
  have hW : MeasurableSet W := measurableSet_le measurable_fst measurable_const
  have hA : MeasurableSet A := by
    change MeasurableSet ({y : Set.Ioi (0 : ℝ) × Sign | y.1 ∈ B} ∩
      {y : Set.Ioi (0 : ℝ) × Sign | y.2 = Sign.minus})
    exact (hB.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hV : MeasurableSet V := hA.preimage measurable_snd
  have hmeasure : (N.restrict W) V =
      N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} := by
    rw [Measure.restrict_apply hV]
    congr 1
    ext z
    simp [W, V, A, and_left_comm, and_comm]
  have hsizeInt : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign =>
      (z.2.1 : ℝ)) (N.restrict W) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      ((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable)
      (ae_of_all _ fun z => le_of_lt z.2.1.2)).mp
    change (∫⁻ z in W, ENNReal.ofReal (z.2.1 : ℝ) ∂N) ≠ ⊤
    simpa [markedJumpSum, W] using hsize
  have hcountInt : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign =>
      t134MarkedBandCorrection B γ z.2) (N.restrict W) := by
    have hconst : IntegrableOn (fun _ : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => γ)
        V (N.restrict W) :=
      integrableOn_const (C := γ) (μ := N.restrict W) (s := V)
        (by rw [hmeasure]; exact hcount) (by simp)
    have hInd : Integrable (V.indicator
        (fun _ : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => γ)) (N.restrict W) :=
      (integrable_indicator_iff hV).2 hconst
    convert hInd using 1
    ext z
    by_cases hz : z.2.1 ∈ B ∧ z.2.2 = Sign.minus <;>
      simp [t134MarkedBandCorrection, V, A, hz]
  have hsizeTerm : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign =>
      κ * (z.2.1 : ℝ)) (N.restrict W) := hsizeInt.const_mul κ
  have hsum := integral_add hsizeTerm hcountInt
  have hsizeEq : ∫ z in W, (z.2.1 : ℝ) ∂N =
      (markedJumpSum N Set.univ u).toReal := by
    calc
      _ = ∫ z, (z.2.1 : ℝ) ∂N.restrict W := rfl
      _ = (∫⁻ z, ENNReal.ofReal (z.2.1 : ℝ) ∂N.restrict W).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun z => le_of_lt z.2.1.property)
          ((measurable_subtypeVal.comp
            (measurable_fst.comp measurable_snd)).aestronglyMeasurable)
      _ = (markedJumpSum N Set.univ u).toReal := by
        simp [markedJumpSum, W]
  have hcountEq : ∫ z in W, t134MarkedBandCorrection B γ z.2 ∂N =
      γ * (N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus}).toReal := by
    calc
      _ = ∫ z, V.indicator
          (fun _ : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => γ) z ∂N.restrict W := by
        congr 1
        funext z
        by_cases hz : z.2.1 ∈ B ∧ z.2.2 = Sign.minus <;>
          simp [t134MarkedBandCorrection, V, A, hz]
      _ = (N.restrict W).real V • γ := integral_indicator_const γ hV
      _ = γ * (N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus}).toReal := by
        rw [measureReal_restrict_apply hV]
        rw [show V ∩ W =
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} by
            ext z
            simp [W, V, A, and_left_comm, and_comm],
          Measure.real_def, smul_eq_mul]
        ring
  calc
    _ = ∫ z in W, (κ * (z.2.1 : ℝ) +
        t134MarkedBandCorrection B γ z.2) ∂N := rfl
    _ = ∫ z in W, κ * (z.2.1 : ℝ) ∂N +
        ∫ z in W, t134MarkedBandCorrection B γ z.2 ∂N := hsum
    _ = κ * (markedJumpSum N Set.univ u).toReal +
        γ * (N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus}).toReal := by
      rw [integral_const_mul, hsizeEq, hcountEq]

/-- T120 turns the deterministic marked-size term in the band integral into
the Lamperti process, leaving precisely its marked-band count. -/
theorem ae_t134MarkedIntegral_eq_lamperti_count_of_T120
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
    (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) (κ γ : ℝ)
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (hSumFinite : ∀ᵐ ω ∂P,
      markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ u ≠ ⊤)
    (hCountFinite : ∀ᵐ ω ∂P,
      taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ u ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧ z.2.2 = Sign.minus} ≠ ⊤) :
    ∀ᵐ ω ∂P,
      ∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u},
        κ * (z.2.1 : ℝ) + t134MarkedBandCorrection
          {x : Set.Ioi (0 : ℝ) |
            -Real.log (r : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
          γ z.2 ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω) =
      κ * (taggedLampertiXi (e ω) (U ω) u).toReal + γ *
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ u ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have h120out := h120 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
  filter_upwards [h120out.1, hSumFinite, hCountFinite] with
    ω hxi hsum hcount
  let N := taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
  have hcountSet :
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ u ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧ z.2.2 = Sign.minus} =
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} := by
    ext z
    simp [B, and_assoc]
  have hcount' : N {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ u ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} ≠ ⊤ := by
    rw [← hcountSet]
    exact hcount
  have hdet := integral_t134MarkedBand_eq_size_count N u B hB κ γ hsum hcount'
  have hxiReal : (taggedLampertiXi (e ω) (U ω) u).toReal =
      (markedJumpSum N Set.univ u).toReal := by
    rw [hxi u]
    exact EReal.toReal_coe_ennreal
  have hdet' := hdet.trans (by rw [← hxiReal])
  rw [← hcountSet] at hdet'
  simpa [N] using hdet'

/-- Independence of a path paired with another variable implies independence
of the path alone by measurable projection. -/
theorem indepFun_excursion_U_of_excursion_sign_U
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (h : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    IndepFun (fun ω t => e ω t) U P := by
  simpa [Function.comp_def] using h.comp measurable_fst measurable_id

/-- T119 supplies finiteness of the Lamperti process, and T120 identifies it
with the marked jump sum; therefore the marked-size sum is finite almost surely. -/
theorem ae_taggedMarkedJumpSum_finite_of_T119_T120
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
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0,
      markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ v ≠ ⊤ := by
  have hU_ind119 := indepFun_excursion_U_of_excursion_sign_U P e s U hU_ind
  have hfinite := h119 P e U he_meas he hU hU_ind119
  have hdecomp := h120 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
  filter_upwards [hfinite.1, hdecomp.1] with ω hxi hsum v
  have hxiV := hxi v
  have hsumV := hsum v
  intro htop
  apply hxiV
  rw [hsumV, htop]
  simp

/-- A Poisson random measure has finite count almost surely on every
measurable set of finite intensity. This follows from its defining Laplace
functional by testing the indicator of the set. -/
theorem ae_poissonRandomMeasure_count_ne_top_of_finite_intensity
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [SigmaFinite μ]
    (N : Ω → Measure α) (hN : IsPoissonRandomMeasure N P μ)
    (A : Set α) (hA : MeasurableSet A) (hμA : μ A < ⊤) :
    ∀ᵐ ω ∂P, N ω A ≠ ⊤ := by
  let f : α → ℝ := A.indicator (fun _ => 1)
  have hfmeas : Measurable f := measurable_const.indicator hA
  have hfnn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hfint : Integrable f μ := by
    exact (integrableOn_const (C := (1 : ℝ)) (μ := μ) (s := A)
      hμA.ne (by simp)).integrable_indicator hA
  rcases hN with ⟨_, hLaplace⟩
  have hInt := (hLaplace f hfmeas hfnn hfint).1
  filter_upwards [hInt] with ω hω
  have hω' : IntegrableOn (fun _ : α => (1 : ℝ)) A (N ω) := by
    apply (integrable_indicator_iff hA).mp
    simpa [f] using hω
  have hfinite : (N ω) A < ⊤ := by
    have h := (integrableOn_const_iff (C := (1 : ℝ)) (μ := N ω)
      (s := A) (by simp)).mp hω'
    rcases h with hzero | hfinite
    · norm_num at hzero
    · exact hfinite
  exact hfinite.ne

/-- Apply the finite-intensity Poisson count fact to the bounded-time,
balanced-height, negative-mark window used in T134. -/
theorem ae_taggedBandWindow_count_finite_of_T120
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
    (r : Set.Ioo (1 / 2 : ℝ) 1) (v : ℝ≥0)
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P,
      taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧ z.2.2 = Sign.minus} ≠ ⊤ := by
  have h120out := h120 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) :=
    Set.Iic v ×ˢ (B ×ˢ {Sign.minus})
  let μ := lebesgueNNReal.prod
    (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hA : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_Iic.prod (hB.prod (measurableSet_singleton Sign.minus))
  have hμA : μ A < ⊤ := by
    dsimp [μ, A, B]
    rw [taggedBandWindow_intensity]
    have hband : levyMeasureTagged
        {x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ≠ ⊤ := by
      rw [levyMeasureTagged_band]
      exact ENNReal.ofReal_ne_top
    have htime : (v : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hmark : (unitInterval.toNNReal (σ p) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.coe_ne_top
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top htime (ENNReal.mul_ne_top hband hmark))
  have hcount := ae_poissonRandomMeasure_count_ne_top_of_finite_intensity
    P μ (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) h120out.2 A hA hμA
  have hset : A = {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
        (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧ z.2.2 = Sign.minus} := by
    ext z
    simp [A, B, and_assoc]
  filter_upwards [hcount] with ω hω
  rw [hset] at hω
  exact hω

/-- The T119 and T120 outputs make the deterministic decomposition applicable
almost surely at every bounded time in the balanced band. -/
theorem ae_t134MarkedIntegral_eq_lamperti_count_of_gates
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
    (r : Set.Ioo (1 / 2 : ℝ) 1) (v : ℝ≥0) (κ γ : ℝ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P,
      ∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ v},
        κ * (z.2.1 : ℝ) + t134MarkedBandCorrection
          {x : Set.Ioi (0 : ℝ) |
            -Real.log (r : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
          γ z.2 ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω) =
      κ * (taggedLampertiXi (e ω) (U ω) v).toReal + γ *
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal := by
  have hsum := ae_taggedMarkedJumpSum_finite_of_T119_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind h119 h120
  have hcount := ae_taggedBandWindow_count_finite_of_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r v h120
  have hsumV : ∀ᵐ ω ∂P,
      markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ v ≠ ⊤ := by
    filter_upwards [hsum] with ω hω
    exact hω v
  exact ae_t134MarkedIntegral_eq_lamperti_count_of_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r v κ γ h120 hsumV hcount



end LISPowerLaw.Proofs.BalancedPoisson

end
