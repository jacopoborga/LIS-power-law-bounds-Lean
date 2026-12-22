module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.KillingEstimates.ExponentIntegrability

/-! Counts of finite-intensity sets are a.e. measurable under a Poisson random measure. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open LISPowerLaw
open scoped ENNReal NNReal unitInterval

namespace LISPowerLaw.Proofs.KillingEstimates

/-- The tagged Lévy measure has finite mass above `log 2`, from its first exponential moment. -/
theorem levyMeasureTagged_logTwo_tail_lt_top
    (a : ℝ) (ha : 0 < a) (haHalf : a < 1 / 2) :
    levyMeasureTagged {x : Set.Ioi (0 : ℝ) | Real.log 2 < (x : ℝ)} < ⊤ := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    (x : ℝ) * Real.exp (a * (x : ℝ))
  let μbase : Measure (Set.Ioi (0 : ℝ)) :=
    Measure.comap (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)) (volume : Measure ℝ)
  have hdMeas : Measurable (fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x)) := by
    fun_prop
  have hdFinite : ∀ᵐ x : Set.Ioi (0 : ℝ) ∂μbase, ENNReal.ofReal (d x) < ⊤ := by
    apply ae_of_all
    intro x
    exact ENNReal.ofReal_lt_top
  have hbaseReal := levy_density_first_exponential_moment_integrable a ha haHalf
  have hbase : Integrable (fun x : Set.Ioi (0 : ℝ) => f x * d x) μbase := by
    have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hbaseReal
    change Integrable (fun x : Set.Ioi (0 : ℝ) =>
      (x : ℝ) * Real.exp (a * (x : ℝ)) *
        (2 * Real.exp (x : ℝ) /
          Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3))) μbase at h
    simpa [f, d, μbase] using h
  have htagged : Integrable f levyMeasureTagged := by
    rw [levyMeasureTagged, integrable_withDensity_iff hdMeas hdFinite]
    convert hbase using 1
    ext x
    simp [f, d]
    exact Or.inl (by positivity)
  let H : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_subtypeVal
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : Set.Ioi (0 : ℝ) → ℝ := fun x => f x / Real.log 2
  have hg : Integrable g levyMeasureTagged := htagged.div_const (Real.log 2)
  have hgnonneg : 0 ≤ᵐ[levyMeasureTagged] g := by
    filter_upwards with x
    have hx : 0 < (x : ℝ) := x.2
    dsimp [g, f]
    positivity
  have hgle : ∀ x ∈ H, 1 ≤ g x := by
    intro x hx
    have hxlog : Real.log 2 < (x : ℝ) := hx
    have hxpos : 0 < (x : ℝ) := lt_trans hlog hxlog
    have hexp : 1 ≤ Real.exp (a * (x : ℝ)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ha.le hxpos.le)
    apply (le_div_iff₀ hlog).2
    dsimp [g, f]
    nlinarith [hxlog.le, mul_nonneg hxpos.le (sub_nonneg.mpr hexp)]
  have hmass : levyMeasureTagged H ≤
      ENNReal.ofReal (∫ x, g x ∂levyMeasureTagged) :=
    hg.measure_le_integral hgnonneg (fun x hx => hgle x hx)
  exact lt_of_le_of_lt hmass ENNReal.ofReal_lt_top

private theorem lebesgueNNReal_Iic_lt_top (t : ℝ≥0) :
    lebesgueNNReal (Set.Iic t) < ⊤ := by
  have hrange : Set.range NNReal.toReal = Set.Ici (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hembed : MeasurableEmbedding NNReal.toReal := by
    change MeasurableEmbedding (Nonneg.val : Nonneg ℝ → ℝ)
    apply Topology.IsEmbedding.measurableEmbedding Nonneg.isEmbedding_val
    change MeasurableSet (Set.range NNReal.toReal)
    rw [hrange]
    exact measurableSet_Ici
  rw [show lebesgueNNReal = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    Measure.comap_apply NNReal.toReal hembed.injective
      hembed.measurableSet_image' _ measurableSet_Iic]
  have himage : NNReal.toReal '' Set.Iic t = Set.Icc 0 (t : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, by exact_mod_cast hu⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨⟨x, hx⟩, by exact_mod_cast hxt, rfl⟩
  rw [himage, Real.volume_Icc]
  simp

/-- The killed-mark slab has finite intensity at every finite time. -/
theorem taggedKilledSlab_intensity_lt_top
    (p : I) (t : ℝ≥0) :
    (lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p)))
      {z | z.1 ≤ t ∧ Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} < ⊤ := by
  let H : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  let K : Set Sign := {Sign.minus}
  have hC : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ t ∧ Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} =
      Set.Iic t ×ˢ (H ×ˢ K) := by
    ext z
    simp [H, K]
  have htime : lebesgueNNReal (Set.Iic t) < ⊤ := lebesgueNNReal_Iic_lt_top t
  have hlevy : levyMeasureTagged H < ⊤ :=
    levyMeasureTagged_logTwo_tail_lt_top (1 / 4) (by norm_num) (by norm_num)
  have hbernoulli : bernoulliMeasure Sign.plus Sign.minus p K < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (Set.subset_univ K))
    simp
  rw [hC, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top htime (ENNReal.mul_lt_top hlevy hbernoulli)

/-- A finite-intensity count is a.e. measurable: its Poisson Laplace functional gives a
measurable exponential, which can be inverted on the a.e. finite count. -/
theorem aemeasurable_count_of_poissonRandomMeasure
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (N : Ω → Measure α) (μ : Measure α) [SigmaFinite μ]
    (hPRM : IsPoissonRandomMeasure N P μ) (C : Set α) (hC : MeasurableSet C)
    (hCfinite : μ C ≠ ⊤) :
    AEMeasurable (fun ω => N ω C) P := by
  classical
  let f : α → ℝ := C.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hC
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ C <;> simp [f, hx]
  have hfint : Integrable f μ :=
    (integrable_indicator_iff hC).2 (integrableOn_const hCfinite)
  rcases hPRM with ⟨_, hPRM⟩
  obtain ⟨hCountInt, hLap, _⟩ := hPRM f hf hf0 hfint
  let G : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (-Real.log r)
  have hG : Measurable G := by fun_prop
  have hGmeas : AEMeasurable (fun ω => G (Real.exp
      (-∫ x, f x ∂N ω))) P := hG.comp_aemeasurable hLap
  have hEq : (fun ω => G (Real.exp (-∫ x, f x ∂N ω))) =ᵐ[P]
      fun ω => N ω C := by
    filter_upwards [hCountInt] with ω hω
    have hfinite : N ω C ≠ ⊤ := by
      have hOn : IntegrableOn (fun _ : α => (1 : ℝ)) C (N ω) :=
        (integrable_indicator_iff hC).mp (by simpa [f] using hω)
      have hfinOr := (integrableOn_const_iff (C := (1 : ℝ))).mp hOn
      rcases hfinOr with hz | hfin
      · norm_num at hz
      · exact ne_of_lt hfin
    have hint : (∫ x, f x ∂N ω) = (N ω C).toReal := by
      calc
        (∫ x, f x ∂N ω) = ∫ x, C.indicator (1 : α → ℝ) x ∂N ω := by rfl
        _ = (N ω).real C := integral_indicator_one hC
        _ = (N ω C).toReal := by rw [Measure.real_def]
    simp [G, hint, hfinite]
  exact hGmeas.congr hEq

end LISPowerLaw.Proofs.KillingEstimates

end
