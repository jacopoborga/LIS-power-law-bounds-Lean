module

public import LISPowerLaw.Proofs.PoissonRM.Moments

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The point measure associated with a finite list of sampled locations. -/
noncomputable def finitePointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → α) : Measure α := ∑ i, Measure.dirac (x i)
/-- Sampling finitely many locations gives a measurable point measure. -/
theorem measurable_finitePointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ} :
    Measurable (fun x : Fin n → α => finitePointMeasure x) := by
  classical
  exact Finset.measurable_sum _ fun i hi =>
    Measure.measurable_dirac.comp (measurable_pi_apply i)

/-- A random finite count and an infinite iid sequence determine a measurable point measure. -/
theorem measurable_finitePointMeasureFromSequence {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (ℕ → α) × ℕ =>
      finitePointMeasure (fun i : Fin p.2 => p.1 i)) := by
  apply measurable_from_prod_countable_left
  intro n
  change Measurable (fun x : ℕ → α =>
    finitePointMeasure (fun i : Fin n => x i))
  apply measurable_finitePointMeasure.comp
  exact measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

/-- Sample space for a finite-mass Poisson block: an iid sequence and an independent count. -/
noncomputable def finitePoissonBlockProbability {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    Measure ((ℕ → α) × ℕ) :=
  Measure.prod (Measure.infinitePi (fun _ : ℕ => ν)) (poissonMeasure r)

theorem isProbabilityMeasure_finitePoissonBlockProbability {α : Type*}
    [MeasurableSpace α] (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (finitePoissonBlockProbability r ν) := by
  dsimp [finitePoissonBlockProbability]
  infer_instance

instance finitePoissonBlockProbability.instIsProbabilityMeasure {α : Type*}
    [MeasurableSpace α] (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (finitePoissonBlockProbability r ν) :=
  isProbabilityMeasure_finitePoissonBlockProbability r ν

theorem hasLaw_finitePoissonBlockCount {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    HasLaw Prod.snd (poissonMeasure r) (finitePoissonBlockProbability r ν) := by
  exact (measurePreserving_snd (μ := Measure.infinitePi (fun _ : ℕ => ν))
    (ν := poissonMeasure r)).hasLaw

theorem hasLaw_finitePoissonBlockSamples {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] :
    HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => ν))
      (finitePoissonBlockProbability r ν) := by
  exact (measurePreserving_fst (μ := Measure.infinitePi (fun _ : ℕ => ν))
    (ν := poissonMeasure r)).hasLaw
/-- The first `n` coordinates of an iid infinite sequence have the finite product law. -/
noncomputable def finRangeEquiv (n : ℕ) : Fin n ≃ {i // i ∈ Finset.range n} where
  toFun i := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  invFun i := ⟨i.val, Finset.mem_range.mp i.property⟩
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

theorem infinitePi_fin_prefix_map {α : Type*} [MeasurableSpace α]
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    (Measure.infinitePi ν).map
      (fun x : ℕ → α => fun i : Fin n => x i) = Measure.pi (fun i : Fin n => ν i) := by
  let s := Finset.range n
  let e : Fin n ≃ {i // i ∈ s} := finRangeEquiv n
  calc
    _ = ((Measure.infinitePi ν).map s.restrict).map
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e.symm) := by
      change (Measure.infinitePi ν).map
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e.symm) ∘ s.restrict) = _
      exact (Measure.map_map (MeasurableEquiv.measurable _)
        (Finset.measurable_restrict s)).symm
    _ = Measure.pi (fun i : Fin n => ν i) := by
      rw [Measure.infinitePi_map_restrict]
      exact Measure.pi_map_piCongrLeft e.symm (fun i : Fin n => ν i)

/-- The finite Poisson block random measure is the sum of its sampled Dirac masses. -/
noncomputable def finitePoissonBlockN {α : Type*} [MeasurableSpace α]
    (ω : (ℕ → α) × ℕ) : Measure α :=
  finitePointMeasure (fun i : Fin ω.2 => ω.1 i)

theorem measurable_finitePoissonBlockN {α : Type*} [MeasurableSpace α] :
    Measurable (finitePoissonBlockN : ((ℕ → α) × ℕ) → Measure α) :=
  measurable_finitePointMeasureFromSequence
/-- A countable sum of measurable random measures is measurable into the Giry space. -/
theorem measurable_sum_randomMeasures {α Ω ι : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [Countable ι] (M : ι → Ω → Measure α)
    (hM : ∀ i, Measurable (M i)) : Measurable (fun ω => Measure.sum (fun i => M i ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hsum : (fun ω : Ω => Measure.sum (fun i => M i ω) s) =
      fun ω => ∑' i, M i ω s := by
    funext ω
    exact Measure.sum_apply _ hs
  rw [hsum]
  exact Measurable.tsum fun i => (Measure.measurable_coe hs).comp (hM i)

/-- Independent finite-mass Poisson blocks on a countable product sample space. -/
noncomputable def countablePoissonBlockProbability {α : Type*} [MeasurableSpace α]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)] :
    Measure (ℕ → (ℕ → α) × ℕ) :=
  Measure.infinitePi (fun i => finitePoissonBlockProbability (r i) (ν i))

/-- The random measure obtained by summing all independent finite Poisson blocks. -/
noncomputable def countablePoissonBlockN {α : Type*} [MeasurableSpace α]
    (ω : ℕ → (ℕ → α) × ℕ) : Measure α :=
  Measure.sum (fun i => finitePoissonBlockN (ω i))

theorem measurable_countablePoissonBlockN {α : Type*} [MeasurableSpace α] :
    Measurable (countablePoissonBlockN : (ℕ → (ℕ → α) × ℕ) → Measure α) := by
  apply measurable_sum_randomMeasures
  intro i
  exact measurable_finitePoissonBlockN.comp (measurable_pi_apply i)

theorem isProbabilityMeasure_countablePoissonBlockProbability {α : Type*}
    [MeasurableSpace α] (r : ℕ → ℝ≥0) (ν : ℕ → Measure α)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (countablePoissonBlockProbability r ν) := by
  dsimp [countablePoissonBlockProbability]
  infer_instance
/-- Nonnegative integrals against the countable block sum are sums of the block integrals. -/
theorem lintegral_countablePoissonBlockN {α : Type*} [MeasurableSpace α]
    (ω : ℕ → (ℕ → α) × ℕ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂countablePoissonBlockN ω =
      ∑' i, ∫⁻ x, f x ∂finitePoissonBlockN (ω i) := by
  rw [countablePoissonBlockN, lintegral_sum_measure]

theorem measurable_laplace_of_randomMeasure {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] (N : Ω → Measure α) (hN : Measurable N)
    (f : α → ℝ) (hf : Measurable f) (_hf0 : ∀ x, 0 ≤ f x) :
    Measurable (fun ω => Real.exp
      (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal))) := by
  have hfof : Measurable (fun x => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf
  exact Real.continuous_exp.measurable.comp (measurable_neg.comp
    (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hfof).comp hN)))

noncomputable def finitePrefixPoissonBlockN {α : Type*} [MeasurableSpace α] (n : ℕ)
    (ω : ℕ → (ℕ → α) × ℕ) : Measure α :=
  ∑ i : Fin n, finitePoissonBlockN (ω i)

/-- A finite prefix of the block construction integrates every strongly measurable real function.
-/
theorem integrable_finitePrefixPoissonBlockN {α : Type*} [MeasurableSpace α] (n : ℕ)
    (ω : ℕ → (ℕ → α) × ℕ) (f : α → ℝ) (hf : StronglyMeasurable f) :
    Integrable f (finitePrefixPoissonBlockN n ω) := by
  rw [finitePrefixPoissonBlockN]
  apply integrable_finsetSum_measure.mpr
  intro i hi
  rw [finitePoissonBlockN, finitePointMeasure]
  exact integrable_finsetSum_measure.mpr fun j hj =>
    integrable_dirac' hf (by simp)

/-- Integrability of the Laplace defect forces every positive level set to have finite mass. -/
theorem measure_ge_pos_level_lt_top_of_integrable_laplace_defect {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ f x} < ∞ := by
  let d : α → ℝ := fun x => 1 - Real.exp (-f x)
  let c : ℝ := 1 - Real.exp (-ε)
  have hc : 0 < c := by
    dsimp [c]
    have hlt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hd0 : ∀ x, 0 ≤ d x := by
    intro x
    dsimp [d]
    have : Real.exp (-f x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hf0 x])
    linarith
  have hdexp : Measurable (fun x => Real.exp (-f x)) :=
    Real.continuous_exp.measurable.comp (measurable_neg.comp hf)
  have hd : Measurable d := by
    change Measurable (fun x => 1 - Real.exp (-f x))
    exact measurable_const.sub hdexp
  have hg : Measurable (fun x => ENNReal.ofReal (d x)) :=
    ENNReal.measurable_ofReal.comp hd
  have hlin : (∫⁻ x, ENNReal.ofReal (d x) ∂μ) < ∞ := by
    have hfin := hfi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    have heq : (fun x => ‖(1 - Real.exp (-f x))‖ₑ) =
        fun x => ENNReal.ofReal (d x) := by
      funext x
      rw [Real.eNorm_eq_ofReal (hd0 x)]
    simpa only [heq] using hfin
  have hmark := MeasureTheory.mul_meas_ge_le_lintegral (μ := μ) hg (ENNReal.ofReal c)
  have hset : {x | ε ≤ f x} ⊆ {x | ENNReal.ofReal c ≤ ENNReal.ofReal (d x)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    dsimp [c, d]
    have hmono : Real.exp (-f x) ≤ Real.exp (-ε) :=
      Real.exp_le_exp.mpr (neg_le_neg hx)
    linarith
  by_contra hnot
  have htop : μ {x | ε ≤ f x} = ∞ := by
    by_contra hne
    exact hnot (lt_top_iff_ne_top.mpr hne)
  have htopLevel : μ {x | ENNReal.ofReal c ≤ ENNReal.ofReal (d x)} = ∞ := by
    apply top_unique
    simpa [htop] using measure_mono (μ := μ) hset
  have hcne : ENNReal.ofReal c ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hc)
  rw [htopLevel] at hmark
  simp [hcne] at hmark
  exact (ne_of_lt hlin) hmark

/-- A bounded cutoff of a nonnegative function to a positive level set is integrable. -/
noncomputable def laplaceLevelCutoff {α : Type*} (f : α → ℝ) (n : ℕ) : α → ℝ :=
  Set.indicator {x | (1 / (n + 1 : ℕ) : ℝ) ≤ f x}
    (fun x => min (f x) (n + 1 : ℝ))

theorem integrable_laplaceLevelCutoff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) (n : ℕ) :
    Integrable (laplaceLevelCutoff f n) μ := by
  let s : Set α := {x | (1 / (n + 1 : ℕ) : ℝ) ≤ f x}
  let u : α → ℝ := fun x => min (f x) (n + 1 : ℝ)
  have hn : 0 < (1 / (n + 1 : ℕ) : ℝ) := by positivity
  have hsmeas : MeasurableSet s := by
    exact measurableSet_le measurable_const hf
  have hsfinite : μ s < ∞ := by
    exact measure_ge_pos_level_lt_top_of_integrable_laplace_defect hf hf0 hfi hn
  have humeas : Measurable u := by
    exact Measurable.min hf measurable_const
  have hu : IntegrableOn u s μ := by
    apply IntegrableOn.of_bound hsfinite (humeas.aestronglyMeasurable.restrict) (n + 1 : ℝ)
    filter_upwards with x
    have hmin0 : 0 ≤ min (f x) (n + 1 : ℝ) := le_min (hf0 x) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hmin0]
    exact min_le_right _ _
  rw [laplaceLevelCutoff, show s.indicator u = laplaceLevelCutoff f n from rfl]
  exact hu.integrable_indicator hsmeas

/-- The level cutoffs increase pointwise to the original nonnegative function. -/
theorem monotone_laplaceLevelCutoff {α : Type*} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    Monotone (fun n => laplaceLevelCutoff f n) := by
  intro m n hmn x
  let qm : ℝ := 1 / (m + 1 : ℕ)
  let qn : ℝ := 1 / (n + 1 : ℕ)
  have hden : (m + 1 : ℕ) ≤ n + 1 := Nat.add_le_add_right hmn 1
  have hdenR : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hden
  have hq : qn ≤ qm := by
    dsimp [qn, qm]
    exact one_div_le_one_div_of_le (by positivity) hdenR
  have hcap : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hden
  change (if qm ≤ f x then min (f x) (m + 1 : ℝ) else 0) ≤
    (if qn ≤ f x then min (f x) (n + 1 : ℝ) else 0)
  by_cases hm : qm ≤ f x
  · have hn : qn ≤ f x := le_trans hq hm
    rw [ite_eq_left hm, ite_eq_left hn]
    exact min_le_min_left (f x) hcap
  · have hnonneg : 0 ≤ laplaceLevelCutoff f n x := by
      change 0 ≤ (if qn ≤ f x then min (f x) (n + 1 : ℝ) else 0)
      by_cases hn : qn ≤ f x
      · rw [ite_eq_left hn]
        exact le_min (hf0 x) (by positivity)
      · rw [ite_eq_right hn]
    rw [ite_eq_right hm]
    exact hnonneg

theorem tendsto_laplaceLevelCutoff {α : Type*} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (x : α) : Tendsto (fun n => laplaceLevelCutoff f n x) atTop (𝓝 (f x)) := by
  let y : ℝ := f x
  have hy0 : 0 ≤ y := hf0 x
  by_cases hy : y = 0
  · have heq : (fun n => laplaceLevelCutoff f n x) =ᶠ[atTop] fun _ => y := by
      filter_upwards with n
      have hq : 0 < (1 / (n + 1 : ℕ) : ℝ) := by positivity
      change (if (1 / (n + 1 : ℕ) : ℝ) ≤ y then min y (n + 1 : ℝ) else 0) = y
      rw [ite_eq_right (by linarith)]
      exact hy.symm ▸ rfl
    exact Tendsto.congr' heq.symm tendsto_const_nhds

  · have hy : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    obtain ⟨N, hN⟩ := exists_nat_gt (max y (1 / y))
    have hNlarge : y < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hNsmall : 1 / y < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have heq : (fun n => laplaceLevelCutoff f n x) =ᶠ[atTop] fun _ => y := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 1 / y < (n + 1 : ℝ) := by linarith
      have hmul := mul_lt_mul_of_pos_left hden hy
      have hcancel : y * (1 / y) = 1 := by field_simp
      rw [hcancel] at hmul
      have hthreshold : (1 / (n + 1 : ℕ) : ℝ) ≤ y := by
        apply (div_le_iff₀ (by positivity)).2
        push_cast
        nlinarith [hmul]
      have hcap : y ≤ (n + 1 : ℝ) := by linarith
      change (if (1 / (n + 1 : ℕ) : ℝ) ≤ y then min y (n + 1 : ℝ) else 0) = y
      rw [ite_eq_left hthreshold, min_eq_left hcap]
    exact Tendsto.congr' heq.symm tendsto_const_nhds

theorem laplaceLevelCutoff_nonneg_le {α : Type*} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : α) : 0 ≤ laplaceLevelCutoff f n x ∧ laplaceLevelCutoff f n x ≤ f x := by
  change (if (1 / (n + 1 : ℕ) : ℝ) ≤ f x then min (f x) (n + 1 : ℝ) else 0) ≥ 0 ∧
    (if (1 / (n + 1 : ℕ) : ℝ) ≤ f x then min (f x) (n + 1 : ℝ) else 0) ≤ f x
  by_cases h : (1 / (n + 1 : ℕ) : ℝ) ≤ f x
  · rw [ite_eq_left h]
    exact ⟨le_min (hf0 x) (by positivity), min_le_left _ _⟩
  · rw [ite_eq_right h]
    exact ⟨le_rfl, hf0 x⟩

/-- The integrals of the Laplace defects of the cutoffs converge to the full defect integral. -/
theorem tendsto_integral_laplaceLevelCutoff_defect {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    Tendsto (fun n => ∫ x, 1 - Real.exp (-laplaceLevelCutoff f n x) ∂μ) atTop
      (𝓝 (∫ x, 1 - Real.exp (-f x) ∂μ)) := by
  let d : α → ℝ := fun x => 1 - Real.exp (-f x)
  let dcut : ℕ → α → ℝ := fun n x => 1 - Real.exp (-laplaceLevelCutoff f n x)
  have hcutmeas : ∀ n, Measurable (laplaceLevelCutoff f n) := by
    intro n
    exact (Measurable.min hf measurable_const).indicator
      (measurableSet_le measurable_const hf)
  have hdcutmeas : ∀ n, Measurable (dcut n) := by
    intro n
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (hcutmeas n)))
  have hdcutnonneg : ∀ n x, 0 ≤ dcut n x := by
    intro n x
    have hcut0 := (laplaceLevelCutoff_nonneg_le hf0 n x).1
    dsimp [dcut]
    have he : Real.exp (-laplaceLevelCutoff f n x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hbound : ∀ n x, ‖dcut n x‖ ≤ d x := by
    intro n x
    have hcut := laplaceLevelCutoff_nonneg_le hf0 n x
    have hmono : Real.exp (-f x) ≤ Real.exp (-laplaceLevelCutoff f n x) :=
      Real.exp_le_exp.mpr (neg_le_neg hcut.2)
    have hnn := hdcutnonneg n x
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp [d, dcut]
    linarith
  have hpoint : ∀ x, Tendsto (fun n => dcut n x) atTop (𝓝 (d x)) := by
    intro x
    have hcont : Continuous (fun t : ℝ => 1 - Real.exp (-t)) := by fun_prop
    have h := (hcont.continuousAt.tendsto).comp (tendsto_laplaceLevelCutoff hf0 x)
    change Tendsto (fun n => 1 - Real.exp (-laplaceLevelCutoff f n x)) atTop
      (𝓝 (1 - Real.exp (-f x)))
    have hfun : (fun n => 1 - Real.exp (-laplaceLevelCutoff f n x)) =
        (fun t : ℝ => 1 - Real.exp (-t)) ∘ fun n => laplaceLevelCutoff f n x := by
      funext n
      rfl
    rw [hfun]
    exact h
  have hDCT := tendsto_integral_of_dominated_convergence d
    (fun n => (hdcutmeas n).aestronglyMeasurable) hfi
    (by intro n; exact Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall hpoint)
  simpa only [d, dcut] using hDCT

/-- Exponentiating the negative real part of an increasing extended integral is continuous
at finite and infinite limits, provided every approximant is finite. -/
theorem tendsto_exp_neg_toReal_of_tendsto_lintegral {a : ℕ → ℝ≥0∞} {A : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 A)) (hfinite : ∀ n, a n ≠ ∞) :
    Tendsto (fun n => Real.exp (-(a n).toReal)) atTop
      (𝓝 (if A = ∞ then 0 else Real.exp (-A.toReal))) := by
  by_cases hA : A = ∞
  · have hreal : Tendsto (fun n => (a n).toReal) atTop atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro b
      obtain ⟨k, hbk⟩ := exists_nat_gt b
      have htop : Tendsto a atTop (𝓝 ∞) := by simpa [hA] using ha
      have hev := (ENNReal.tendsto_nhds_top_iff_nat).1 htop k
      filter_upwards [hev] with n hn
      have hle := ENNReal.toReal_mono (hfinite n) hn.le
      exact le_of_lt (hbk.trans_le hle)
    have hneg := tendsto_neg_atTop_atBot.comp hreal
    have hlim := Real.tendsto_exp_atBot.comp hneg
    have hsource : (fun n => Real.exp (-(a n).toReal)) =
        Real.exp ∘ fun n => -(a n).toReal := by
      funext n
      rfl
    rw [hsource]
    have hcomp : (Real.exp ∘ fun n => -(a n).toReal) =
        Real.exp ∘ Neg.neg ∘ fun n => (a n).toReal := by
      funext n
      rfl
    rw [hcomp]
    simpa [hA] using hlim
  · have hreal : Tendsto (fun n => (a n).toReal) atTop (𝓝 (A.toReal)) :=
      (ENNReal.tendsto_toReal_iff hfinite hA).mpr ha
    have hneg := hreal.neg
    have hlim := Real.continuous_exp.continuousAt.tendsto.comp hneg
    have hsource : (fun n => Real.exp (-(a n).toReal)) =
        Real.exp ∘ fun n => -(a n).toReal := by
      funext n
      rfl
    rw [hsource]
    simpa [hA] using hlim

/-- Monotone convergence of the extended integrals of the level cutoffs. -/
theorem tendsto_lintegral_laplaceLevelCutoff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (laplaceLevelCutoff f n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
  let F : ℕ → α → ℝ≥0∞ := fun n x => ENNReal.ofReal (laplaceLevelCutoff f n x)
  have hcutmeas : ∀ n, Measurable (laplaceLevelCutoff f n) := by
    intro n
    exact (Measurable.min hf measurable_const).indicator
      (measurableSet_le measurable_const hf)
  have hFmeas : ∀ n, AEMeasurable (F n) μ := by
    intro n
    exact (ENNReal.measurable_ofReal.comp (hcutmeas n)).aemeasurable
  have hmono : ∀ᵐ x ∂μ, Monotone (fun n => F n x) := by
    filter_upwards with x
    intro m n hmn
    exact ENNReal.ofReal_le_ofReal (monotone_laplaceLevelCutoff hf0 hmn x)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (f x))) := by
    filter_upwards with x
    have h := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_laplaceLevelCutoff hf0 x)
    have hfun : (fun n => F n x) =
        ENNReal.ofReal ∘ fun n => laplaceLevelCutoff f n x := by
      funext n
      rfl
    rw [hfun]
    exact h
  simpa only [F] using lintegral_tendsto_of_tendsto_of_monotone hFmeas hmono hpoint
/-- If each cutoff is integrable against a measure, its real Laplace transforms converge to the
extended Laplace transform of the original function. -/
theorem tendsto_exp_neg_integral_laplaceLevelCutoff {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : ∀ n, Integrable (laplaceLevelCutoff f n) ν) :
    Tendsto (fun n => Real.exp (-(∫ x, laplaceLevelCutoff f n x ∂ν))) atTop
      (𝓝 (if ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ∞ then 0
        else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal)))) := by
  let a : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ENNReal.ofReal (laplaceLevelCutoff f n x) ∂ν
  have ha : Tendsto a atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν)) :=
    tendsto_lintegral_laplaceLevelCutoff hf hf0
  have hfinite : ∀ n, a n ≠ ∞ := by
    intro n
    exact (hfi n).lintegral_lt_top.ne
  have hexp := tendsto_exp_neg_toReal_of_tendsto_lintegral ha hfinite
  have hrealEq (n : ℕ) : a n = ENNReal.ofReal (∫ x, laplaceLevelCutoff f n x ∂ν) := by
    dsimp [a]
    have hi := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun x => (laplaceLevelCutoff_nonneg_le hf0 n x).1))
      (hfi n).1
    rw [hi, ENNReal.ofReal_toReal ((hfi n).lintegral_lt_top.ne)]
  have hfun : (fun n => Real.exp (-(a n).toReal)) =
      (fun n => Real.exp (-(∫ x, laplaceLevelCutoff f n x ∂ν))) := by
    funext n
    rw [hrealEq n, ENNReal.toReal_ofReal]
    exact integral_nonneg (fun x => (laplaceLevelCutoff_nonneg_le hf0 n x).1)
  rw [← hfun]
  exact hexp

/-- The Laplace defect of a vanishing positive rescaling tends to zero under an integrable
Laplace defect. -/
theorem tendsto_integral_scaled_laplace_defect {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    Tendsto (fun n : ℕ => ∫ x, 1 - Real.exp (-(f x / (n + 1 : ℝ))) ∂μ) atTop (𝓝 0) := by
  let d : ℕ → α → ℝ := fun n x => 1 - Real.exp (-(f x / (n + 1 : ℝ)))
  let g : α → ℝ := fun x => 1 - Real.exp (-f x)
  have hdmeas : ∀ n, Measurable (d n) := by
    intro n
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (hf.div_const _)))
  have hd0 : ∀ n x, 0 ≤ d n x := by
    intro n x
    dsimp [d]
    have harg : 0 ≤ f x / (n + 1 : ℝ) := div_nonneg (hf0 x) (by positivity)
    have he : Real.exp (-(f x / (n + 1 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hbound : ∀ n x, ‖d n x‖ ≤ g x := by
    intro n x
    have hscale : 0 ≤ f x / (n + 1 : ℝ) := div_nonneg (hf0 x) (by positivity)
    have hle : f x / (n + 1 : ℝ) ≤ f x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hf0 x]
    have hExp : Real.exp (-f x) ≤ Real.exp (-(f x / (n + 1 : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg hle)
    rw [Real.norm_eq_abs, abs_of_nonneg (hd0 n x)]
    dsimp [d, g]
    linarith
  have hpoint : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0) := by
    intro x
    have hrecip0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hrecip1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      change Tendsto ((fun k : ℕ => (1 : ℝ) / (k : ℝ)) ∘
        (fun n : ℕ => n + 1)) atTop (𝓝 0)
      exact hrecip0
    have hrecip : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hEq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) =
          fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        funext n
        simp
      rw [hEq]
      exact hrecip1
    have harg : Tendsto (fun n : ℕ => f x / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, one_div, one_mul] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x))).mul hrecip)
    have hcont : Continuous (fun t : ℝ => 1 - Real.exp (-t)) := by fun_prop
    have h := hcont.continuousAt.tendsto.comp harg
    have hfun : (fun n : ℕ => d n x) =
        (fun t : ℝ => 1 - Real.exp (-t)) ∘ (fun n : ℕ => f x / (n + 1 : ℝ)) := by
      funext n
      rfl
    rw [hfun]
    simpa using h
  have hDCT := tendsto_integral_of_dominated_convergence g
    (fun n => (hdmeas n).aestronglyMeasurable) hfi
    (by intro n; exact Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall hpoint)
  simpa only [d, integral_zero] using hDCT

theorem measurable_finitePrefixPoissonBlockN {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (finitePrefixPoissonBlockN n :
      (ℕ → (ℕ → α) × ℕ) → Measure α) := by
  classical
  exact Finset.measurable_sum Finset.univ fun i hi =>
    measurable_finitePoissonBlockN.comp (measurable_pi_apply (i : ℕ))

theorem integrable_finitePointMeasure_aux {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → α) (f : α → ℝ) (hf : StronglyMeasurable f) :
    Integrable f (finitePointMeasure x) := by
  classical
  rw [finitePointMeasure]
  exact integrable_finsetSum_measure.mpr fun i hi => integrable_dirac' hf (by simp)

theorem integrable_bounded_probability_aux {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℝ) (hF : Measurable F)
    (hbound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ 1) : Integrable F P :=
  (MemLp.of_bound hF.aestronglyMeasurable 1 hbound).integrable le_rfl

/-- Integration against a finite point measure is the corresponding finite sample sum. -/
theorem integral_finitePointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → α) (f : α → ℝ) (hf : StronglyMeasurable f) :
    ∫ y, f y ∂finitePointMeasure x = ∑ i, f (x i) := by
  classical
  rw [finitePointMeasure, integral_finsetSum_measure]
  · simp only [integral_dirac' _ _ hf]
  · intro i hi
    exact integrable_dirac' hf (by simp)

theorem integrable_finitePointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → α) (f : α → ℝ) (hf : StronglyMeasurable f) :
    Integrable f (finitePointMeasure x) := by
  classical
  rw [finitePointMeasure]
  exact integrable_finsetSum_measure.mpr fun i hi => integrable_dirac' hf (by simp)

/-- The Laplace functional of a finite point measure is the product over its sampled points. -/
theorem laplace_finitePointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → α) (f : α → ℝ) (hf : StronglyMeasurable f) :
    Real.exp (-(∫ y, f y ∂finitePointMeasure x)) =
      ∏ i, Real.exp (-f (x i)) := by
  rw [integral_finitePointMeasure x f hf, ← Finset.sum_neg_distrib]
  exact Real.exp_sum Finset.univ fun i => -f (x i)


end LISPowerLaw.Proofs.PoissonRM

end
