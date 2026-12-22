module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D65_levyMeasureSelected
public import LISPowerLaw.Proofs.KillingEstimates.ExponentIntegrability

/-! Integral decomposition for the selected Lévy measure. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates
theorem setIntegral_levyMeasureTagged_eq_density
    (s : Set (Set.Ioi (0 : ℝ))) (hs : MeasurableSet s)
    (f : Set.Ioi (0 : ℝ) → ℝ) :
    ∫ x in s, f x ∂levyMeasureTagged =
      ∫ x in s, (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) * f x
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  have hd : Measurable fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x) := by
    apply ENNReal.measurable_ofReal.comp
    dsimp [d]
    fun_prop
  have htop : ∀ᵐ x ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)).restrict s,
      ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  rw [show levyMeasureTagged =
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)).withDensity
        (fun x => ENNReal.ofReal (d x)) by rfl]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hd htop f hs]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (by dsimp [d]; positivity)]
  simp [d, smul_eq_mul]

theorem integral_levyMeasureSelected_eq
    (p : Set.Ioo (0 : ℝ) 1) (f : Set.Ioi (0 : ℝ) → ℝ)
    (hf : Integrable f (levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2}))
    (hg : Integrable f (levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)})) :
    ∫ x, f x ∂levyMeasureSelected p =
      (∫ x in {x | (x : ℝ) ≤ Real.log 2}, f x ∂levyMeasureTagged) +
        (p : ℝ) * ∫ x in {x | Real.log 2 < (x : ℝ)}, f x ∂levyMeasureTagged := by
  rw [levyMeasureSelected, integral_add_measure hf (hg.smul_measure_nnreal)]
  have hscale :
      ∫ x, f x ∂Real.toNNReal (p : ℝ) •
          levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)} =
        (p : ℝ) * ∫ x, f x ∂levyMeasureTagged.restrict
          {x | Real.log 2 < (x : ℝ)} := by
    calc
      _ = ((Real.toNNReal (p : ℝ) : ℝ≥0) : ℝ) *
          ∫ x, f x ∂levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)} := by
            rw [integral_smul_nnreal_measure]
            rfl
      _ = _ := by rw [Real.coe_toNNReal _ p.property.1.le]
  calc
    _ = (∫ x in {x | (x : ℝ) ≤ Real.log 2}, f x ∂levyMeasureTagged) +
        ∫ x, f x ∂Real.toNNReal (p : ℝ) • levyMeasureTagged.restrict
          {x | Real.log 2 < (x : ℝ)} := rfl
    _ = _ := congrArg _ hscale

theorem phiS_eq_selectedIntegral_under_integrability
    (p : Set.Ioo (0 : ℝ) 1) (q : Set.Ioi (-(1 / 2 : ℝ)))
    (h₁ : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-((q : ℝ) * (x : ℝ))))
      (levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2}))
    (h₂ : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-((q : ℝ) * (x : ℝ))))
      (levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)}))
    (h₁d : IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) *
        (1 - Real.exp (-((q : ℝ) * (x : ℝ)))))
      {x | (x : ℝ) ≤ Real.log 2}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)))
    (h₂d : IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) *
        (1 - Real.exp (-((q : ℝ) * (x : ℝ)))))
      {x | Real.log 2 < (x : ℝ)}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) :
    PhiS p q = ∫ x, (1 - Real.exp (-((q : ℝ) * (x : ℝ)))) ∂levyMeasureSelected p := by
  let s₁ : Set (Set.Ioi (0 : ℝ)) := {x | (x : ℝ) ≤ Real.log 2}
  let s₂ : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    1 - Real.exp (-((q : ℝ) * (x : ℝ)))
  have hs₁ : MeasurableSet s₁ := by
    dsimp [s₁]
    exact measurableSet_le measurable_subtypeVal measurable_const
  have hs₂ : MeasurableSet s₂ := by
    dsimp [s₂]
    exact measurableSet_lt measurable_const measurable_subtypeVal
  have hind₁ : (Set.Ioc (0 : ℝ) (Real.log 2)).indicator (fun _ => (1 : ℝ)) ∘
      ((↑) : Set.Ioi (0 : ℝ) → ℝ) = s₁.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : (x : ℝ) ≤ Real.log 2
    · simp [s₁, Set.indicator, Set.mem_Ioc, hx]
      exact x.property
    · simp [s₁, Set.indicator, Set.mem_Ioc, hx]
  have hind₂ : (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) ∘
      ((↑) : Set.Ioi (0 : ℝ) → ℝ) = s₂.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : Real.log 2 < (x : ℝ)
    · simp [s₂, Set.indicator, Set.mem_Ioi, hx]
    · simp [s₂, Set.indicator, Set.mem_Ioi, hx]
  have hselected := integral_levyMeasureSelected_eq p f h₁ h₂
  have hselected' : ∫ x, f x ∂levyMeasureSelected p =
      (∫ x in s₁, d x * f x ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) +
        (p : ℝ) * ∫ x in s₂, d x * f x
          ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
    rw [hselected, setIntegral_levyMeasureTagged_eq_density s₁ hs₁ f,
      setIntegral_levyMeasureTagged_eq_density s₂ hs₂ f]
  have hpoint : ∀ x : Set.Ioi (0 : ℝ),
      f x * ((s₁.indicator (fun _ => (1 : ℝ))) x +
        (p : ℝ) * (s₂.indicator (fun _ => (1 : ℝ))) x) * d x =
      (s₁.indicator (fun y => d y * f y)) x +
        (p : ℝ) * (s₂.indicator (fun y => d y * f y)) x := by
    intro x
    by_cases hx : (x : ℝ) ≤ Real.log 2
    · have hx₂ : ¬ Real.log 2 < (x : ℝ) := not_lt.mpr hx
      simp [s₁, s₂, Set.indicator, hx, hx₂]
      ring
    · have hx₂ : Real.log 2 < (x : ℝ) := lt_of_not_ge hx
      simp [s₁, s₂, Set.indicator, hx, hx₂]
      ring
  have hpoint' : ∀ x : Set.Ioi (0 : ℝ),
      d x * f x * ((s₁.indicator (fun _ => (1 : ℝ))) x +
        (p : ℝ) * (s₂.indicator (fun _ => (1 : ℝ))) x) =
      (s₁.indicator (fun y => d y * f y)) x +
        (p : ℝ) * (s₂.indicator (fun y => d y * f y)) x := by
    intro x
    have hx := hpoint x
    calc
      _ = f x * ((s₁.indicator (fun _ => (1 : ℝ))) x +
          (p : ℝ) * (s₂.indicator (fun _ => (1 : ℝ))) x) * d x := by ring
      _ = _ := hx
  have hphi : PhiS p q =
      ∫ x, f x * ((s₁.indicator fun _ => (1 : ℝ)) x +
        (p : ℝ) * (s₂.indicator fun _ => (1 : ℝ)) x) * d x
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
    unfold PhiS
    rw [← integral_subtype_comap measurableSet_Ioi
      (fun x : ℝ => (1 - Real.exp (-((q : ℝ) * x))) *
        ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))]
    apply integral_congr_ae
    filter_upwards [] with x
    have h₁x := congrFun hind₁ x
    have h₂x := congrFun hind₂ x
    change (Set.Ioc (0 : ℝ) (Real.log 2)).indicator (fun _ => (1 : ℝ)) (x : ℝ) =
      s₁.indicator (fun _ => (1 : ℝ)) x at h₁x
    change (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) (x : ℝ) =
      s₂.indicator (fun _ => (1 : ℝ)) x at h₂x
    change (1 - Real.exp (-((q : ℝ) * (x : ℝ)))) *
        ((Set.Ioc (0 : ℝ) (Real.log 2)).indicator (fun _ => (1 : ℝ)) (x : ℝ) +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) (x : ℝ)) *
        (2 * Real.exp (x : ℝ) /
          Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) = _
    rw [← h₁x, ← h₂x]
  have hsum :
      ∫ x, d x * f x * ((s₁.indicator (fun _ => (1 : ℝ))) x +
        (p : ℝ) * (s₂.indicator (fun _ => (1 : ℝ))) x)
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) =
      (∫ x in s₁, d x * f x ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) +
        (p : ℝ) * ∫ x in s₂, d x * f x
          ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
    have hleft : Integrable (s₁.indicator (fun x => d x * f x))
        (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
      (integrable_indicator_iff hs₁).2 h₁d
    have hright : Integrable (s₂.indicator (fun x => d x * f x))
        (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
      (integrable_indicator_iff hs₂).2 h₂d
    rw [show (fun x => d x * f x *
        ((s₁.indicator fun _ => (1 : ℝ)) x +
          (p : ℝ) * (s₂.indicator fun _ => (1 : ℝ)) x)) =
        (s₁.indicator (fun x => d x * f x)) +
          (fun x => (p : ℝ) * (s₂.indicator (fun x => d x * f x)) x) from by
            funext x
            exact hpoint' x]
    calc
      _ = (∫ x, s₁.indicator (fun x => d x * f x) x
            ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) +
          ∫ x, (p : ℝ) * s₂.indicator (fun x => d x * f x) x
            ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
              exact integral_add hleft (hright.const_mul (p : ℝ))
      _ = (∫ x, s₁.indicator (fun x => d x * f x) x
            ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) +
          (p : ℝ) * ∫ x, s₂.indicator (fun x => d x * f x) x
            ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by rw [integral_const_mul]
      _ = (∫ x in s₁, d x * f x ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) +
          (p : ℝ) * ∫ x in s₂, d x * f x
            ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
              rw [integral_indicator hs₁, integral_indicator hs₂]
  rw [hphi]
  calc
    _ = ∫ x, d x * f x * ((s₁.indicator (fun _ => (1 : ℝ))) x +
        (p : ℝ) * (s₂.indicator (fun _ => (1 : ℝ))) x)
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
    _ = (∫ x in s₁, d x * f x ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) +
        (p : ℝ) * ∫ x in s₂, d x * f x
          ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := hsum
    _ = ∫ x, f x ∂levyMeasureSelected p := hselected'.symm

theorem selected_levy_exponent_at_lambda_of_integrability
    (p : Set.Ioo (0 : ℝ) 1)
    (h₁ : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (lambdaLower p * (x : ℝ)))
      (levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2}))
    (h₂ : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (lambdaLower p * (x : ℝ)))
      (levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)}))
    (h₁d : IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) *
        (1 - Real.exp (lambdaLower p * (x : ℝ))))
      {x | (x : ℝ) ≤ Real.log 2}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)))
    (h₂d : IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) *
        (1 - Real.exp (lambdaLower p * (x : ℝ))))
      {x | Real.log 2 < (x : ℝ)}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))) :
    ∫ x, (1 - Real.exp (lambdaLower p * (x : ℝ)))
        ∂levyMeasureSelected p =
      -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) := by
  obtain ⟨_hpos, hhalf⟩ := (lambdaLower_spec p).choose
  let q : Set.Ioi (-(1 / 2 : ℝ)) := ⟨-lambdaLower p, neg_lt_neg hhalf⟩
  have hPhi := phiS_eq_selectedIntegral_under_integrability p q
    (by simpa [q] using h₁) (by simpa [q] using h₂)
    (by simpa [q] using h₁d) (by simpa [q] using h₂d)
  calc
    _ = PhiS p q := by simpa [q] using hPhi.symm
    _ = -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) :=
      (lambdaLower_spec p).choose_spec

theorem exp_sub_one_le_mul_exp (t : ℝ) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have hsmall : 1 - Real.exp (-t) ≤ t := by
    have h := Real.add_one_le_exp (-t)
    linarith
  calc
    Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    _ ≤ Real.exp t * t := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos t).le
    _ = t * Real.exp t := by ring

theorem selected_exponent_integrability
    (a : ℝ) (ha : 0 < a) (haHalf : a < 1 / 2) :
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (a * (x : ℝ)))
      (levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2}) ∧
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (a * (x : ℝ)))
      (levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)}) ∧
    IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) *
        (1 - Real.exp (a * (x : ℝ))))
      {x | (x : ℝ) ≤ Real.log 2}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) ∧
    IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) *
        (1 - Real.exp (a * (x : ℝ))))
      {x | Real.log 2 < (x : ℝ)}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  let mom : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    (x : ℝ) * Real.exp (a * (x : ℝ))
  have hbaseReal := levy_density_first_exponential_moment_integrable a ha haHalf
  have hbase : Integrable (fun x : Set.Ioi (0 : ℝ) => mom x * d x)
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
    have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hbaseReal
    apply h.congr
    filter_upwards [] with x
    simp [mom, d]
  have hdMeas : Measurable fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x) := by
    apply ENNReal.measurable_ofReal.comp
    dsimp [d]
    fun_prop
  have hdFinite : ∀ᵐ x : Set.Ioi (0 : ℝ) ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)),
      ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have htagMom : Integrable mom levyMeasureTagged := by
    rw [levyMeasureTagged, integrable_withDensity_iff hdMeas hdFinite]
    apply hbase.congr
    filter_upwards [] with x
    simp [mom, d, ENNReal.toReal_ofReal (by positivity : 0 ≤ d x)]
  have hmomMeas : Measurable fun x : Set.Ioi (0 : ℝ) => Real.exp (a * (x : ℝ)) - 1 := by
    fun_prop
  have hpos : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (a * (x : ℝ)) - 1) levyMeasureTagged := by
    apply (htagMom.const_mul a).mono' hmomMeas.aestronglyMeasurable
    filter_upwards [] with x
    have hb := exp_sub_one_le_mul_exp (a * (x : ℝ))
    have hexp1 : 0 ≤ Real.exp (a * (x : ℝ)) - 1 := by
      have ht : 0 ≤ a * (x : ℝ) := mul_nonneg ha.le x.property.le
      have h := Real.add_one_le_exp (a * (x : ℝ))
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg hexp1]
    simpa [mom, mul_assoc, mul_left_comm, mul_comm] using
      hb
  have hposDensity' : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      d x * (Real.exp (a * (x : ℝ)) - 1))
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun x : Set.Ioi (0 : ℝ) => d x * (Real.exp (a * (x : ℝ)) - 1))
        (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by fun_prop
    apply (hbase.const_mul a).mono' hmeas
    filter_upwards [] with x
    have hb := exp_sub_one_le_mul_exp (a * (x : ℝ))
    have hexp1 : 0 ≤ Real.exp (a * (x : ℝ)) - 1 := by
      have ht : 0 ≤ a * (x : ℝ) := mul_nonneg ha.le x.property.le
      have h := Real.add_one_le_exp (a * (x : ℝ))
      nlinarith
    have hdnonneg : 0 ≤ d x := by dsimp [d]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdnonneg hexp1)]
    dsimp [mom, d]
    calc
      _ ≤ a * ((x : ℝ) * Real.exp (a * (x : ℝ)) *
          (2 * Real.exp (x : ℝ) /
            Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3))) := by
              calc
                _ ≤ d x * ((a * (x : ℝ)) * Real.exp (a * (x : ℝ))) :=
                  mul_le_mul_of_nonneg_left hb hdnonneg
                _ = _ := by ring
      _ = _ := by ring
  have hposDensity : IntegrableOn (fun x : Set.Ioi (0 : ℝ) =>
      d x * (Real.exp (a * (x : ℝ)) - 1))
      Set.univ (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) := by
    simpa [IntegrableOn] using hposDensity'
  have hneg := hpos.neg
  have hnegLow := hneg.mono_measure
    (μ := levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2}) Measure.restrict_le_self
  have hnegHigh := hneg.mono_measure
    (μ := levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)}) Measure.restrict_le_self
  have hnegDensity := hposDensity.neg
  have hnegDensityLow : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => -(d x * (Real.exp (a * (x : ℝ)) - 1)))
      {x | (x : ℝ) ≤ Real.log 2}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
    IntegrableOn.mono_set hnegDensity (Set.subset_univ _)
  have hnegDensityHigh : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => -(d x * (Real.exp (a * (x : ℝ)) - 1)))
      {x | Real.log 2 < (x : ℝ)}
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
    IntegrableOn.mono_set hnegDensity (Set.subset_univ _)
  constructor
  · convert hnegLow using 1
    ext x
    simp only [Pi.neg_apply]
    ring
  constructor
  · convert hnegHigh using 1
    ext x
    simp only [Pi.neg_apply]
    ring
  constructor
  · convert hnegDensityLow using 1
    ext x
    ring
  · convert hnegDensityHigh using 1
    ext x
    ring

theorem selected_levy_exponent_at_lambda (p : Set.Ioo (0 : ℝ) 1) :
    ∫ x, (1 - Real.exp (lambdaLower p * (x : ℝ)))
        ∂levyMeasureSelected p =
      -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) := by
  obtain ⟨hpos, hhalf⟩ := (lambdaLower_spec p).choose
  obtain ⟨h₁, h₂, h₁d, h₂d⟩ :=
    selected_exponent_integrability (lambdaLower p) hpos hhalf
  exact selected_levy_exponent_at_lambda_of_integrability p h₁ h₂ h₁d h₂d

theorem selected_subordinator_T127_data (p : Set.Ioo (0 : ℝ) 1) :
    levyMeasureSelected p ≠ 0 ∧
      (∫ x, (1 - Real.exp (lambdaLower p * (x : ℝ)))
        ∂levyMeasureSelected p =
        -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi))) ∧
      Integrable (fun x : Set.Ioi (0 : ℝ) =>
        (x : ℝ) * Real.exp (lambdaLower p * (x : ℝ)))
        (levyMeasureSelected p) := by
  let lam : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  have hval := selected_levy_exponent_at_lambda p
  have hnonneg : 0 < lam := by
    have hp : 0 < 1 - (p : ℝ) := by linarith [p.property.2]
    have hpi : 0 < 2 / Real.pi := by positivity
    have hsqrt : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 hpi
    dsimp [lam]
    positivity
  have hν : levyMeasureSelected p ≠ 0 := by
    intro hzero
    have hval0 := hval
    rw [hzero] at hval0
    have hzeroeq : (0 : ℝ) = -lam := by simpa [lam] using hval0
    linarith
  obtain ⟨hpos, hhalf⟩ := (lambdaLower_spec p).choose
  have hderiv := selected_levy_derivative_integrable p (lambdaLower p) hpos hhalf
  exact ⟨hν, hval, hderiv⟩

theorem selected_levy_exponential_moment_integrable
    (p : Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (lambdaLower p * (x : ℝ)) - 1) (levyMeasureSelected p) := by
  obtain ⟨_hν, _hval, hderiv⟩ := selected_subordinator_T127_data p
  obtain ⟨hpos, _hhalf⟩ := (lambdaLower_spec p).choose
  have hmeas : Measurable fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (lambdaLower p * (x : ℝ)) - 1 := by
    fun_prop
  apply (hderiv.const_mul (lambdaLower p)).mono' hmeas.aestronglyMeasurable
  filter_upwards [] with x
  have ht : 0 ≤ lambdaLower p * (x : ℝ) := mul_nonneg hpos.le x.property.le
  have hb := exp_sub_one_le_mul_exp (lambdaLower p * (x : ℝ))
  have hexp1 : 0 ≤ Real.exp (lambdaLower p * (x : ℝ)) - 1 := by
    have h := Real.add_one_le_exp (lambdaLower p * (x : ℝ))
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hexp1]
  simpa [mul_assoc, mul_left_comm, mul_comm] using hb

theorem exp_neg_rpow_eq_exp_neg_mul (x ζ : ℝ) :
    Real.exp (-x) ^ ζ = Real.exp (-ζ * x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (-x)), Real.log_exp]
  congr 1
  ring
end LISPowerLaw.Proofs.KillingEstimates

end
