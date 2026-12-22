module

public import LISPowerLaw.Proofs.PoissonRM.Construction

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Nonnegative integrals against a finite point measure are finite sums of sampled values. -/
theorem lintegral_finitePointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (x : Fin n → α) (g : α → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂finitePointMeasure x = ∑ i, g (x i) := by
  classical
  rw [finitePointMeasure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac' _ hg]

/-- Under iid probability sampling, the expected mass of a finite point measure is the count
times the one-point integral. -/
theorem lintegral_finitePointMeasure_iid {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (g : α → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x : Fin n → α, ∫⁻ y, g y ∂finitePointMeasure x
      ∂Measure.pi (fun _ : Fin n => ν) = (n : ℝ≥0∞) * ∫⁻ y, g y ∂ν := by
  have hsum (x : Fin n → α) :
      (∫⁻ y, g y ∂finitePointMeasure x) = ∑ i : Fin n, g (x i) :=
    lintegral_finitePointMeasure x g hg
  calc
    _ = ∫⁻ x : Fin n → α, ∑ i ∈ Finset.univ, g (x i)
        ∂Measure.pi (fun _ : Fin n => ν) := by
      apply lintegral_congr_ae
      filter_upwards with x
      simpa using (hsum x)
    _ = ∑ i ∈ Finset.univ, ∫⁻ x : Fin n → α, g (x i)
        ∂Measure.pi (fun _ : Fin n => ν) := by
      exact lintegral_finsetSum Finset.univ
        (fun i hi => hg.comp (measurable_pi_apply i))
    _ = ∑ i : Fin n, ∫⁻ y, g y ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      change ∫⁻ x : Fin n → α, (g ∘ Function.eval i) x
          ∂Measure.pi (fun _ : Fin n => ν) = _
      rw [lintegral_comp hg (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq]
    _ = (n : ℝ≥0∞) * ∫⁻ y, g y ∂ν := by simp

/-- The mean of a Poisson count is its rate. -/
theorem integral_nat_poissonMeasure (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  rw [integral_poissonMeasure]
  let a : ℕ → ℝ := fun n => (r : ℝ) ^ n / (n.factorial : ℝ)
  let b : ℕ → ℝ := fun n => Real.exp (-(r : ℝ)) * a n * (n : ℝ)
  have ha := NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  have hshift : (fun n : ℕ => b (n + 1)) = fun n =>
      (Real.exp (-(r : ℝ)) * (r : ℝ)) * a n := by
    funext n
    dsimp [a, b]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hbshift : Summable (fun n : ℕ => b (n + 1)) := by
    rw [hshift]
    exact ha.summable.mul_left _
  have hb : Summable b := (summable_nat_add_iff 1).1 hbshift
  calc
    _ = ∑' n : ℕ, b n := by
      apply tsum_congr
      intro n
      dsimp [b, a]
      ring
    _ = b 0 + ∑' n : ℕ, b (n + 1) := hb.tsum_eq_zero_add
    _ = (Real.exp (-(r : ℝ)) * (r : ℝ)) * Real.exp (r : ℝ) := by
      rw [hshift, tsum_mul_left]
      simp only [b, a, Nat.cast_zero, pow_zero, Nat.factorial_zero, mul_zero,
        zero_add]
      simpa only [← Real.exp_eq_exp_ℝ] using congrArg
        (fun x : ℝ => (Real.exp (-(r : ℝ)) * (r : ℝ)) * x) ha.tsum_eq
    _ = (r : ℝ) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) := by ring
    _ = (r : ℝ) := by rw [← Real.exp_add]; simp

/-- The expected Poisson count as an ENNReal integral. -/
theorem lintegral_nat_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) := by
  let a : ℕ → ℝ := fun n => (r : ℝ) ^ n / (n.factorial : ℝ)
  let b : ℕ → ℝ := fun n => Real.exp (-(r : ℝ)) * a n * (n : ℝ)
  have ha := NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  have hshift : (fun n : ℕ => b (n + 1)) = fun n =>
      (Real.exp (-(r : ℝ)) * (r : ℝ)) * a n := by
    funext n
    dsimp [a, b]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hbshift : Summable (fun n : ℕ => b (n + 1)) := by
    rw [hshift]
    exact ha.summable.mul_left _
  have hb : Summable b := (summable_nat_add_iff 1).1 hbshift
  have hsum : ∑' n : ℕ, b n = (r : ℝ) := by
    have h := integral_nat_poissonMeasure r
    rw [integral_poissonMeasure] at h
    convert h using 1
    apply tsum_congr
    intro n
    dsimp [b, a]
    ring
  rw [poissonMeasure, lintegral_sum_measure]
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (b n) := by
      apply tsum_congr
      intro n
      simp only [b, a, lintegral_smul_measure]
      have hmeas : Measurable (fun k : ℕ => (k : ℝ≥0∞)) := by fun_prop
      rw [lintegral_dirac' _ hmeas]
      rw [smul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = ENNReal.ofReal (∑' n : ℕ, b n) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg
      · intro n
        dsimp [b, a]
        positivity
      · exact hb
    _ = (r : ℝ≥0∞) := by rw [hsum]; simp

/-- The expected integral against the first `n` iid samples. -/
theorem lintegral_finitePointMeasure_infinitePi_prefix {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) (g : α → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x : ℕ → α, ∫⁻ y, g y ∂finitePointMeasure (fun i : Fin n => x i)
      ∂Measure.infinitePi (fun _ : ℕ => ν) = (n : ℝ≥0∞) * ∫⁻ y, g y ∂ν := by
  let pref : (ℕ → α) → (Fin n → α) := fun x i => x i
  have hpref : Measurable pref :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have hF : Measurable (fun x : Fin n → α =>
      ∫⁻ y, g y ∂finitePointMeasure x) := by
    rw [show (fun x : Fin n → α => ∫⁻ y, g y ∂finitePointMeasure x) =
        fun x => ∑ i : Fin n, g (x i) from by
          funext x
          exact lintegral_finitePointMeasure x g hg]
    exact Finset.measurable_sum _ fun i hi => hg.comp (measurable_pi_apply i)
  calc
    _ = ∫⁻ x : ℕ → α, (fun y : Fin n → α =>
        ∫⁻ z, g z ∂finitePointMeasure y) (pref x)
        ∂Measure.infinitePi (fun _ : ℕ => ν) := rfl
    _ = ∫⁻ y : Fin n → α, ∫⁻ z, g z ∂finitePointMeasure y
        ∂Measure.pi (fun _ : Fin n => ν) := by
      rw [← infinitePi_fin_prefix_map (fun _ : ℕ => ν) n,
        lintegral_map hF hpref]
    _ = (n : ℝ≥0∞) * ∫⁻ y, g y ∂ν :=
      lintegral_finitePointMeasure_iid ν g hg

/-- The expected integral against a finite Poisson block is its intensity integral. -/
theorem lintegral_finitePoissonBlockN {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] (g : α → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂finitePoissonBlockN ω
      ∂finitePoissonBlockProbability r ν = r * ∫⁻ x, g x ∂ν := by
  let F : (ℕ → α) × ℕ → ℝ≥0∞ := fun ω =>
    ∫⁻ x, g x ∂finitePoissonBlockN ω
  have hF_eq : F = fun ω => ∑ i : Fin ω.2, g (ω.1 i) := by
    funext ω
    dsimp [F, finitePoissonBlockN]
    exact lintegral_finitePointMeasure _ _ hg
  have hF : Measurable F := by
    rw [hF_eq]
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun x : ℕ → α => ∑ i : Fin n, g (x i))
    exact Finset.measurable_sum _ fun i hi => hg.comp (measurable_pi_apply (i : ℕ))
  calc
    _ = ∫⁻ ω, F ω ∂finitePoissonBlockProbability r ν := rfl
    _ = ∫⁻ n, ∫⁻ x : ℕ → α, F (x, n)
        ∂Measure.infinitePi (fun _ : ℕ => ν) ∂poissonMeasure r := by
      change ∫⁻ ω, F ω ∂(Measure.prod
        (Measure.infinitePi (fun _ : ℕ => ν)) (poissonMeasure r)) = _
      exact lintegral_prod_symm' F hF
    _ = ∫⁻ n, (n : ℝ≥0∞) * ∫⁻ x, g x ∂ν ∂poissonMeasure r := by
      apply lintegral_congr_ae
      filter_upwards with n
      rw [show (fun x : ℕ → α => F (x, n)) = fun x =>
          ∫⁻ y, g y ∂finitePointMeasure (fun i : Fin n => x i) from by
            funext x
            rw [hF_eq]
            exact (lintegral_finitePointMeasure _ _ hg).symm]
      exact lintegral_finitePointMeasure_infinitePi_prefix ν n g hg
    _ = r * ∫⁻ x, g x ∂ν := by
      rw [lintegral_mul_const (∫⁻ x, g x ∂ν) (by fun_prop),
        lintegral_nat_poissonMeasure]

/-- The countable block construction has expected integral equal to the sum of block intensities. -/
theorem lintegral_expected_countablePoissonBlockN {α : Type*} [MeasurableSpace α]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂countablePoissonBlockN ω
      ∂countablePoissonBlockProbability r ν =
      ∑' i, r i * ∫⁻ x, g x ∂ν i := by
  let G : ℕ → (ℕ → (ℕ → α) × ℕ) → ℝ≥0∞ := fun i ω =>
    ∫⁻ x, g x ∂finitePoissonBlockN (ω i)
  have hGmeas (i : ℕ) : Measurable (G i) :=
    (Measure.measurable_lintegral hg).comp
      (measurable_finitePoissonBlockN.comp (measurable_pi_apply i))
  calc
    _ = ∫⁻ ω, ∑' i, G i ω ∂countablePoissonBlockProbability r ν := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact lintegral_countablePoissonBlockN ω g
    _ = ∑' i, ∫⁻ ω, G i ω ∂countablePoissonBlockProbability r ν := by
      rw [lintegral_tsum]
      exact fun i => (hGmeas i).aemeasurable
    _ = ∑' i, r i * ∫⁻ x, g x ∂ν i := by
      apply tsum_congr
      intro i
      let H : ((ℕ → α) × ℕ) → ℝ≥0∞ := fun z =>
        ∫⁻ x, g x ∂finitePoissonBlockN z
      have hH : Measurable H :=
        (Measure.measurable_lintegral hg).comp measurable_finitePoissonBlockN
      change ∫⁻ ω, (H ∘ Function.eval i) ω
        ∂countablePoissonBlockProbability r ν = _
      rw [lintegral_comp hH (measurable_pi_apply i)]
      change ∫⁻ ω : (ℕ → α) × ℕ, H ω
        ∂Measure.map (Function.eval i)
          (Measure.infinitePi (fun j : ℕ => finitePoissonBlockProbability (r j) (ν j))) = _
      rw [(measurePreserving_eval_infinitePi
        (fun j : ℕ => finitePoissonBlockProbability (r j) (ν j)) i).map_eq]
      exact lintegral_finitePoissonBlockN (r i) (ν i) g hg

/-- Integrating over a countable measurable partition decomposes a nonnegative integral into
the integrals over the blocks. -/
theorem lintegral_eq_tsum_restrict_partition {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B : ℕ → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : (⋃ i, B i) = Set.univ) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ = ∑' i, ∫⁻ x, g x ∂μ.restrict (B i) := by
  have hdecomp : μ = Measure.sum (fun i => μ.restrict (B i)) := by
    calc
      μ = μ.restrict (⋃ i, B i) := by rw [hcover, Measure.restrict_univ]
      _ = Measure.sum (fun i => μ.restrict (B i)) := Measure.restrict_iUnion hdisj hB
  calc
    ∫⁻ x, g x ∂μ = ∫⁻ x, g x ∂Measure.sum (fun i => μ.restrict (B i)) := by
      conv_lhs => rw [hdecomp]
    _ = _ := lintegral_sum_measure g (fun i => μ.restrict (B i))

/-- A finite measure is its mass times its normalized probability measure, at the level of
nonnegative integrals. -/
theorem lintegral_finiteMeasure_normalize {α : Type*} [MeasurableSpace α] [Nonempty α]
    (m : FiniteMeasure α) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂(m : Measure α) = m.mass * ∫⁻ x, g x ∂(m.normalize : Measure α) := by
  have hm : (m : Measure α) = m.mass • (m.normalize : Measure α) :=
    congrArg (fun ρ : FiniteMeasure α => (ρ : Measure α)) m.self_eq_mass_smul_normalize
  rw [hm, lintegral_smul_measure]
  rfl

/-- The real integral against a finite measure is its mass times the normalized probability
integral. -/
theorem integral_finiteMeasure_normalize {α : Type*} [MeasurableSpace α] [Nonempty α]
    (m : FiniteMeasure α) (f : α → ℝ) :
    ∫ x, f x ∂(m : Measure α) = (m.mass : ℝ) * ∫ x, f x ∂(m.normalize : Measure α) := by
  have hm : (m : Measure α) = m.mass • (m.normalize : Measure α) :=
    congrArg (fun ρ : FiniteMeasure α => (ρ : Measure α)) m.self_eq_mass_smul_normalize
  rw [hm, integral_smul_nnreal_measure]
  rfl

/-- The finite-measure block obtained by restricting a measure to a finite-mass set. -/
noncomputable def finiteMeasure_restrictBlock {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B : Set α) (hμB : μ B < ∞) : FiniteMeasure α :=
  ⟨μ.restrict B, isFiniteMeasure_restrict.mpr hμB.ne⟩
/-- Using each restricted intensity as the mass times its normalized law, the countable block
construction has expected intensity exactly `μ`. -/
theorem lintegral_countablePoissonBlockN_of_partition {α : Type*} [MeasurableSpace α]
    [Nonempty α] (μ : Measure α) (B : ℕ → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : (⋃ i, B i) = Set.univ) (hfinite : ∀ i, μ (B i) < ∞)
    (g : α → ℝ≥0∞) (hg : Measurable g) :
    let m : ℕ → FiniteMeasure α := fun i => finiteMeasure_restrictBlock μ (B i) (hfinite i)
    let r : ℕ → ℝ≥0 := fun i => (m i).mass
    let ν : ℕ → Measure α := fun i => (m i).normalize
    ∫⁻ ω, ∫⁻ x, g x ∂countablePoissonBlockN ω
      ∂countablePoissonBlockProbability r ν = ∫⁻ x, g x ∂μ := by
  dsimp
  let m : ℕ → FiniteMeasure α := fun i => finiteMeasure_restrictBlock μ (B i) (hfinite i)
  let r : ℕ → ℝ≥0 := fun i => (m i).mass
  let ν : ℕ → Measure α := fun i => (m i).normalize
  have hprob (i : ℕ) : IsProbabilityMeasure (ν i) := by
    dsimp [ν]
    infer_instance
  calc
    _ = ∑' i, r i * ∫⁻ x, g x ∂ν i :=
      @lintegral_expected_countablePoissonBlockN α _ r ν hprob g hg
    _ = ∑' i, ∫⁻ x, g x ∂μ.restrict (B i) := by
      apply tsum_congr
      intro i
      dsimp [r, ν]
      rw [← lintegral_finiteMeasure_normalize (m i) g]
      rfl
    _ = ∫⁻ x, g x ∂μ :=
      (lintegral_eq_tsum_restrict_partition μ B hB hdisj hcover g).symm

/-- Finite expected nonnegative mass implies that the sampled mass is finite almost surely. -/
theorem ae_lintegral_ne_top_of_expected_lintegral_ne_top {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω) (N : Ω → Measure α)
    (hN : Measurable N) (g : α → ℝ≥0∞) (hg : Measurable g)
    (hfinite : ∫⁻ ω, ∫⁻ x, g x ∂N ω ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∫⁻ x, g x ∂N ω ≠ ∞ := by
  have hmeas : AEMeasurable (fun ω => ∫⁻ x, g x ∂N ω) P :=
    ((Measure.measurable_lintegral hg).comp hN).aemeasurable
  filter_upwards [ae_lt_top' hmeas hfinite] with ω hω
  exact hω.ne

/-- A nonnegative measurable real function with finite lower integral is integrable. -/
theorem integrable_ofReal_of_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfinite : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞) : Integrable f μ := by
  have hg : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (ENNReal.measurable_ofReal.comp hf).aemeasurable
  have h := integrable_toReal_of_lintegral_ne_top hg hfinite
  convert h using 1
  funext x
  simp [ENNReal.toReal_ofReal (hf0 x)]

/-- Every integrable nonnegative test function is integrable against the constructed countable
Poisson measure almost surely. -/
theorem ae_integrable_countablePoissonBlockN_of_partition {α : Type*}
    [MeasurableSpace α] [Nonempty α] (μ : Measure α) (B : ℕ → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : (⋃ i, B i) = Set.univ) (hfinite : ∀ i, μ (B i) < ∞)
    (f : α → ℝ) (hf : Integrable f μ) (hfmeas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    let m : ℕ → FiniteMeasure α := fun i => finiteMeasure_restrictBlock μ (B i) (hfinite i)
    let r : ℕ → ℝ≥0 := fun i => (m i).mass
    let ν : ℕ → Measure α := fun i => (m i).normalize
    ∀ᵐ ω ∂countablePoissonBlockProbability r ν,
      Integrable f (countablePoissonBlockN ω) := by
  dsimp
  let m : ℕ → FiniteMeasure α := fun i => finiteMeasure_restrictBlock μ (B i) (hfinite i)
  let r : ℕ → ℝ≥0 := fun i => (m i).mass
  let ν : ℕ → Measure α := fun i => (m i).normalize
  have hprob (i : ℕ) : IsProbabilityMeasure (ν i) := by
    dsimp [ν]
    infer_instance
  have hgfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := by
    rw [← lintegral_eNorm_of_nonneg hf0]
    exact hf.hasFiniteIntegral.ne
  have hEfin : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂countablePoissonBlockN ω
      ∂countablePoissonBlockProbability r ν ≠ ∞ := by
    rw [@lintegral_countablePoissonBlockN_of_partition α _ _ μ B hB hdisj hcover hfinite
      (fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hfmeas)]
    exact hgfin
  have hfiniteAE := ae_lintegral_ne_top_of_expected_lintegral_ne_top
    (countablePoissonBlockProbability r ν) countablePoissonBlockN
    (measurable_countablePoissonBlockN (α := α)) (fun x => ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp hfmeas) hEfin
  filter_upwards [hfiniteAE] with ω hω
  exact integrable_ofReal_of_lintegral_ne_top (countablePoissonBlockN ω) f
    hfmeas hf0 hω

/-- Integrals over normalized finite restrictions form a summable series with the original
integral as its sum. -/
theorem hasSum_integral_restrictBlock_normalize {α : Type*} [MeasurableSpace α]
    [Nonempty α] (μ : Measure α) (B : ℕ → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : (⋃ i, B i) = Set.univ) (hfinite : ∀ i, μ (B i) < ∞)
    (f : α → ℝ) (hf : Integrable f μ) :
    HasSum (fun i => (finiteMeasure_restrictBlock μ (B i) (hfinite i)).mass *
      ∫ x, f x ∂((finiteMeasure_restrictBlock μ (B i) (hfinite i)).normalize : Measure α))
      (∫ x, f x ∂μ) := by
  let m : ℕ → FiniteMeasure α := fun i => finiteMeasure_restrictBlock μ (B i) (hfinite i)
  have hdecomp : μ = Measure.sum (fun i => μ.restrict (B i)) := by
    calc
      μ = μ.restrict (⋃ i, B i) := by rw [hcover, Measure.restrict_univ]
      _ = Measure.sum (fun i => μ.restrict (B i)) := Measure.restrict_iUnion hdisj hB
  have hfsum : Integrable f (Measure.sum (fun i => μ.restrict (B i))) := by
    rw [← hdecomp]
    exact hf
  have hsum := hasSum_integral_measure hfsum
  have hsum' : HasSum (fun i => ∫ x, f x ∂μ.restrict (B i)) (∫ x, f x ∂μ) := by
    convert hsum using 1
    conv_lhs => rw [hdecomp]
  apply HasSum.congr_fun hsum'
  intro i
  change (m i).mass * ∫ x, f x ∂((m i).normalize : Measure α) =
    ∫ x, f x ∂(m i : Measure α)
  exact (integral_finiteMeasure_normalize (m i) f).symm

theorem integrable_of_norm_le_one_of_isProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℝ) (hF : Measurable F)
    (hbound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ 1) : Integrable F P :=
  (MemLp.of_bound hF.aestronglyMeasurable 1 hbound).integrable le_rfl

/-- The Laplace defect exponents of the normalized blocks are summable whenever the defect is
integrable under the full intensity. -/
theorem hasSum_poissonBlock_laplace_defect_of_partition {α : Type*}
    [MeasurableSpace α] [Nonempty α] (μ : Measure α) (B : ℕ → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : (⋃ i, B i) = Set.univ) (hfinite : ∀ i, μ (B i) < ∞)
    (f : α → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hdef : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    HasSum (fun i => ((finiteMeasure_restrictBlock μ (B i) (hfinite i)).mass : ℝ) *
      (1 - ∫ x, Real.exp (-f x) ∂((finiteMeasure_restrictBlock μ (B i)
        (hfinite i)).normalize : Measure α)))
      (∫ x, 1 - Real.exp (-f x) ∂μ) := by
  let d : α → ℝ := fun x => 1 - Real.exp (-f x)
  have hsum := hasSum_integral_restrictBlock_normalize μ B hB hdisj hcover hfinite d hdef
  have hterm (i : ℕ) :
      ((finiteMeasure_restrictBlock μ (B i) (hfinite i)).mass : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂
          ((finiteMeasure_restrictBlock μ (B i) (hfinite i)).normalize : Measure α)) =
        ((finiteMeasure_restrictBlock μ (B i) (hfinite i)).mass : ℝ) *
          ∫ x, d x ∂((finiteMeasure_restrictBlock μ (B i) (hfinite i)).normalize : Measure α) := by
    let ν : Measure α := (finiteMeasure_restrictBlock μ (B i) (hfinite i)).normalize
    have hprob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hExp : Integrable (fun x => Real.exp (-f x)) ν := by
      apply integrable_of_norm_le_one_of_isProbability ν _ (by fun_prop)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hf0 x])
    have hconst : Integrable (fun _ : α => (1 : ℝ)) ν := by
      apply integrable_of_norm_le_one_of_isProbability ν _ measurable_const
      filter_upwards with x
      simp
    have hidentity : ∫ x, d x ∂ν = 1 - ∫ x, Real.exp (-f x) ∂ν := by
      change ∫ x, (1 - Real.exp (-f x)) ∂ν = _
      rw [integral_sub hconst hExp]
      simp
    rw [hidentity]
  have hsum' : HasSum (fun i =>
      ((finiteMeasure_restrictBlock μ (B i) (hfinite i)).mass : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂
          ((finiteMeasure_restrictBlock μ (B i) (hfinite i)).normalize : Measure α)))
      (∫ x, d x ∂μ) := HasSum.congr_fun hsum (fun i => hterm i)
  exact hsum'

/-- A sigma-finite measure has a countable measurable partition into finite-measure blocks. -/
theorem exists_disjoint_finiteMeasure_partition {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] :
    ∃ B : ℕ → Set α, (∀ i, MeasurableSet (B i)) ∧
      Pairwise (Function.onFun Disjoint B) ∧ (⋃ i, B i) = Set.univ ∧
      ∀ i, μ (B i) < ∞ := by
  refine ⟨disjointed (spanningSets μ), ?_, disjoint_disjointed _, ?_, ?_⟩
  · intro i
    exact MeasurableSet.disjointed (measurableSet_spanningSets μ) i
  · rw [iUnion_disjointed, iUnion_spanningSets]
  · intro i
    exact (measure_mono (disjointed_subset (spanningSets μ) i)).trans_lt
      (measure_spanningSets_lt_top μ i)

/-- The probability generating function of a Poisson count, for every real argument. -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    ∫ n, t ^ n ∂poissonMeasure r = Real.exp ((r : ℝ) * (t - 1)) := by
  rw [integral_poissonMeasure]
  let q : ℝ := (r : ℝ) * t
  have hsum := NormedSpace.expSeries_div_hasSum_exp q
  calc
    ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • t ^ n =
        ∑' n : ℕ, Real.exp (-(r : ℝ)) * (q ^ n / (n.factorial : ℝ)) := by
      apply tsum_congr
      intro n
      simp only [smul_eq_mul]
      dsimp [q]
      ring
    _ = Real.exp (-(r : ℝ)) * Real.exp q := by
      calc
        _ = NormedSpace.exp (-(r : ℝ)) * NormedSpace.exp q := by
          simpa only [← Real.exp_eq_exp_ℝ] using
            (hsum.mul_left (NormedSpace.exp (-(r : ℝ)))).tsum_eq
        _ = Real.exp (-(r : ℝ)) * Real.exp q := by
          simp only [← Real.exp_eq_exp_ℝ]
    _ = Real.exp ((r : ℝ) * (t - 1)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [q]
      ring
/-- The Laplace transform of finitely many iid points factors into one-point transforms. -/
theorem integral_iid_prod_exp_neg {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {n : ℕ} (f : α → ℝ) :
    ∫ x : Fin n → α, ∏ i, Real.exp (-f (x i)) ∂Measure.pi (fun _ : Fin n => ν) =
      (∫ x, Real.exp (-f x) ∂ν) ^ n := by
  simpa using integral_fintype_prod_eq_pow (ι := Fin n) (E := α)
    (f := fun x => Real.exp (-f x)) (μ := ν)
/-- The fixed-count point-measure Laplace functional under an infinite iid sequence. -/
theorem integral_infinitePi_prefix_finitePointMeasure_laplace {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ}
    (f : α → ℝ) (hf : StronglyMeasurable f) :
    ∫ x : ℕ → α, Real.exp (-(∫ y, f y ∂finitePointMeasure (fun i : Fin n => x i)))
      ∂Measure.infinitePi (fun _ : ℕ => ν) = (∫ y, Real.exp (-f y) ∂ν) ^ n := by
  let pref : (ℕ → α) → (Fin n → α) := fun x i => x i
  have hpref : Measurable pref :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have hprod : Measurable (fun y : Fin n → α => ∏ i, Real.exp (-f (y i))) := by
    fun_prop
  calc
    _ = ∫ x : ℕ → α, ∏ i : Fin n, Real.exp (-f (x i))
        ∂Measure.infinitePi (fun _ : ℕ => ν) := by
      apply integral_congr_ae
      filter_upwards with x
      exact laplace_finitePointMeasure (fun i : Fin n => x i) f hf
    _ = ∫ y : Fin n → α, ∏ i, Real.exp (-f (y i))
        ∂Measure.pi (fun _ : Fin n => ν) := by
      rw [← infinitePi_fin_prefix_map (fun _ : ℕ => ν) n]
      symm
      exact integral_map (φ := pref) hpref.aemeasurable
        (hprod.aestronglyMeasurable)
    _ = _ := integral_iid_prod_exp_neg ν f

/-- A finite-mass Poisson block with iid points has the Laplace functional prescribed by its
intensity. The inner power is the transform of the iid sample conditional on its count. -/
theorem poisson_iid_block_laplace {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) (f : α → ℝ) :
    ∫ n, (∫ x, Real.exp (-f x) ∂ν) ^ n ∂poissonMeasure r =
      Real.exp ((r : ℝ) * ((∫ x, Real.exp (-f x) ∂ν) - 1)) := by
  exact integral_pow_poissonMeasure r (∫ x, Real.exp (-f x) ∂ν)
/-- The iid-sequence and Poisson-count construction has the finite-block Laplace functional. -/
theorem finitePoissonBlockProbability_laplace {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : StronglyMeasurable f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ ω, Real.exp (-(∫ x, f x ∂finitePoissonBlockN ω))
      ∂finitePoissonBlockProbability r ν =
      Real.exp ((r : ℝ) * ((∫ x, Real.exp (-f x) ∂ν) - 1)) := by
  let F : (ℕ → α) × ℕ → ℝ := fun ω =>
    Real.exp (-(∫ x, f x ∂finitePoissonBlockN ω))
  have hsummeas : Measurable (fun ω : (ℕ → α) × ℕ =>
      ∑ i : Fin ω.2, f (ω.1 i)) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun x : ℕ → α => ∑ i : Fin n, f (x i))
    exact Finset.measurable_sum Finset.univ fun i hi =>
      hf.measurable.comp (measurable_pi_apply (i : ℕ))
  have hF_eq : F = fun ω => Real.exp (-(∑ i : Fin ω.2, f (ω.1 i))) := by
    funext ω
    simp only [F, finitePoissonBlockN]
    rw [integral_finitePointMeasure _ _ hf]
  have hFmeas : Measurable F := by
    rw [hF_eq]
    fun_prop
  have hFbound : ∀ᵐ ω ∂finitePoissonBlockProbability r ν, ‖F ω‖ ≤ 1 := by
    filter_upwards with ω
    rw [hF_eq, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    have hs : 0 ≤ ∑ i : Fin ω.2, f (ω.1 i) :=
      Finset.sum_nonneg fun i hi => hf0 _
    linarith
  have hFint : Integrable F (finitePoissonBlockProbability r ν) := by
    change Integrable F
      (Measure.prod (Measure.infinitePi (fun _ : ℕ => ν)) (poissonMeasure r))
    apply integrable_of_norm_le_one_of_isProbability _ F hFmeas
    simpa only [finitePoissonBlockProbability] using hFbound
  calc
    _ = ∫ n, ∫ x : ℕ → α, F (x, n)
        ∂Measure.infinitePi (fun _ : ℕ => ν) ∂poissonMeasure r :=
      integral_prod_symm F hFint
    _ = ∫ n, (∫ x : ℕ → α, Real.exp
        (-(∫ y, f y ∂finitePointMeasure (fun i : Fin n => x i)))
        ∂Measure.infinitePi (fun _ : ℕ => ν)) ∂poissonMeasure r := by
      apply integral_congr_ae
      filter_upwards with n
      apply integral_congr_ae
      filter_upwards with x
      rfl
    _ = ∫ n, (∫ y, Real.exp (-f y) ∂ν) ^ n ∂poissonMeasure r := by
      apply integral_congr_ae
      filter_upwards with n
      exact integral_infinitePi_prefix_finitePointMeasure_laplace ν f hf
    _ = _ := poisson_iid_block_laplace r ν f

theorem measurable_finitePoissonBlockLaplace {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : StronglyMeasurable f) :
    Measurable (fun ω : (ℕ → α) × ℕ =>
      Real.exp (-(∫ x, f x ∂finitePoissonBlockN ω))) := by
  have hsummeas : Measurable (fun ω : (ℕ → α) × ℕ =>
      ∑ i : Fin ω.2, f (ω.1 i)) := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun x : ℕ → α => ∑ i : Fin n, f (x i))
    exact Finset.measurable_sum Finset.univ fun i hi =>
      hf.measurable.comp (measurable_pi_apply (i : ℕ))
  have hEq : (fun ω : (ℕ → α) × ℕ =>
      Real.exp (-(∫ x, f x ∂finitePoissonBlockN ω))) =
      fun ω => Real.exp (-(∑ i : Fin ω.2, f (ω.1 i))) := by
    funext ω
    simp only [finitePoissonBlockN]
    rw [integral_finitePointMeasure _ _ hf]
  rw [hEq]
  exact Real.continuous_exp.measurable.comp (measurable_neg.comp hsummeas)

/-- A finite sum of independent Poisson blocks has the Laplace functional of the summed
block intensities. -/
theorem finiteSumPoissonBlocks_laplace {α : Type*} [MeasurableSpace α] {n : ℕ}
    (r : Fin n → ℝ≥0) (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (f : α → ℝ) (hf : StronglyMeasurable f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ ω : (i : Fin n) → (ℕ → α) × ℕ,
      Real.exp (-(∫ x, f x ∂(∑ i, finitePoissonBlockN (ω i))))
        ∂Measure.pi (fun i => finitePoissonBlockProbability (r i) (ν i)) =
      Real.exp (∑ i, (r i : ℝ) * ((∫ x, Real.exp (-f x) ∂(ν i)) - 1)) := by
  let G : (i : Fin n) → ((ℕ → α) × ℕ) → ℝ := fun i ω =>
    Real.exp (-(∫ x, f x ∂finitePoissonBlockN ω))
  have hpoint (ω : (i : Fin n) → (ℕ → α) × ℕ) :
      Real.exp (-(∫ x, f x ∂(∑ i, finitePoissonBlockN (ω i)))) = ∏ i, G i (ω i) := by
    have hInt (i : Fin n) : Integrable f (finitePoissonBlockN (ω i)) := by
      exact integrable_finitePointMeasure_aux _ f hf
    have hsum : ∫ x, f x ∂(∑ i, finitePoissonBlockN (ω i)) =
        ∑ i, ∫ x, f x ∂finitePoissonBlockN (ω i) := by
      rw [integral_finsetSum_measure]
      · exact fun i hi => hInt i
    rw [hsum, ← Finset.sum_neg_distrib]
    exact Real.exp_sum Finset.univ fun i => -(∫ x, f x ∂finitePoissonBlockN (ω i))
  calc
    _ = ∫ ω : (i : Fin n) → (ℕ → α) × ℕ, ∏ i, G i (ω i)
        ∂Measure.pi (fun i => finitePoissonBlockProbability (r i) (ν i)) := by
      apply integral_congr_ae
      filter_upwards with ω
      exact hpoint ω
    _ = ∏ i, ∫ ω : (ℕ → α) × ℕ, G i ω
        ∂finitePoissonBlockProbability (r i) (ν i) :=
      integral_fintype_prod_eq_prod G
    _ = ∏ i, Real.exp ((r i : ℝ) * ((∫ x, Real.exp (-f x) ∂ν i) - 1)) := by
      congr 1
      funext i
      exact finitePoissonBlockProbability_laplace (r i) (ν i) f hf hf0
    _ = _ := by rw [← Real.exp_sum]

/-- The first finitely many coordinates of the countable independent block product have the
corresponding finite-sum Laplace functional. -/
theorem countablePoissonBlocks_finitePrefix_laplace {α : Type*} [MeasurableSpace α]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (n : ℕ) (f : α → ℝ) (hf : StronglyMeasurable f) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ ω : ℕ → (ℕ → α) × ℕ,
      Real.exp (-(∫ x, f x ∂(∑ i : Fin n, finitePoissonBlockN (ω i))))
        ∂countablePoissonBlockProbability r ν =
      Real.exp (∑ i : Fin n,
        (r i : ℝ) * ((∫ x, Real.exp (-f x) ∂(ν i)) - 1)) := by
  let blockP : ℕ → Measure ((ℕ → α) × ℕ) :=
    fun i => finitePoissonBlockProbability (r i) (ν i)
  let pref : (ℕ → (ℕ → α) × ℕ) → (Fin n → (ℕ → α) × ℕ) :=
    fun ω i => ω i
  let G : (Fin n → (ℕ → α) × ℕ) → ℝ := fun ω =>
    Real.exp (-(∫ x, f x ∂(∑ i, finitePoissonBlockN (ω i))))
  have hGfactor (ω : Fin n → (ℕ → α) × ℕ) : G ω =
      ∏ i, Real.exp (-(∫ x, f x ∂finitePoissonBlockN (ω i))) := by
    change Real.exp (-(∫ x, f x ∂(∑ i, finitePoissonBlockN (ω i)))) = _
    have hInt (i : Fin n) : Integrable f (finitePoissonBlockN (ω i)) :=
      integrable_finitePointMeasure _ f hf
    have hsum : ∫ x, f x ∂(∑ i, finitePoissonBlockN (ω i)) =
        ∑ i, ∫ x, f x ∂finitePoissonBlockN (ω i) := by
      rw [integral_finsetSum_measure]
      exact fun i hi => hInt i
    rw [hsum, ← Finset.sum_neg_distrib]
    exact Real.exp_sum Finset.univ fun i => -(∫ x, f x ∂finitePoissonBlockN (ω i))
  have hGmeas : Measurable G := by
    rw [show G = fun ω => ∏ i, Real.exp
      (-(∫ x, f x ∂finitePoissonBlockN (ω i))) from funext hGfactor]
    exact Finset.measurable_prod Finset.univ fun i hi =>
      (measurable_finitePoissonBlockLaplace f hf).comp (measurable_pi_apply i)
  have hpref : Measurable pref :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  calc
    _ = ∫ ω : Fin n → (ℕ → α) × ℕ, G ω
        ∂Measure.pi (fun i : Fin n => blockP i) := by
      rw [← infinitePi_fin_prefix_map blockP n]
      symm
      exact integral_map (φ := pref) hpref.aemeasurable hGmeas.aestronglyMeasurable
    _ = _ := finiteSumPoissonBlocks_laplace (fun i => r i) (fun i => ν i)
      f hf hf0

/-- Monotone assembly of the independent blocks preserves the Laplace formula whenever the
sampled sum is integrable almost surely and the block exponents are summable. -/
theorem countablePoissonBlocks_laplace_of_ae_integrable {α : Type*} [MeasurableSpace α]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (f : α → ℝ) (hf : StronglyMeasurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : ∀ᵐ ω ∂countablePoissonBlockProbability r ν,
      Integrable f (countablePoissonBlockN ω))
    (hb : Summable (fun i => (r i : ℝ) *
      (1 - ∫ x, Real.exp (-f x) ∂ν i))) :
    ∫ ω, Real.exp (-(∫ x, f x ∂countablePoissonBlockN ω))
      ∂countablePoissonBlockProbability r ν =
      Real.exp (-(∑' i, (r i : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂ν i))) := by
  let blockP : ℕ → Measure ((ℕ → α) × ℕ) :=
    fun i => finitePoissonBlockProbability (r i) (ν i)
  let P := countablePoissonBlockProbability r ν
  let F : ℕ → (ℕ → (ℕ → α) × ℕ) → ℝ := fun n ω =>
    Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂finitePrefixPoissonBlockN n ω).toReal))
  let Ffull : (ℕ → (ℕ → α) × ℕ) → ℝ := fun ω =>
    Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂countablePoissonBlockN ω).toReal))
  have hNmeas : Measurable countablePoissonBlockN :=
    measurable_countablePoissonBlockN (α := α)
  have hFfullmeas : Measurable Ffull := by
    apply measurable_laplace_of_randomMeasure countablePoissonBlockN hNmeas f
      hf.measurable hf0
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    exact measurable_laplace_of_randomMeasure (finitePrefixPoissonBlockN n)
      (measurable_finitePrefixPoissonBlockN n) f hf.measurable hf0
  have hFbound : ∀ n ω, ‖F n ω‖ ≤ 1 := by
    intro n ω
    change ‖Real.exp (-((∫⁻ x, ENNReal.ofReal (f x)
      ∂finitePrefixPoissonBlockN n ω).toReal))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr ENNReal.toReal_nonneg
  have hFint : ∀ n, Integrable (F n) P := by
    intro n
    change Integrable (F n)
      (Measure.infinitePi blockP)
    apply integrable_bounded_probability_aux (Measure.infinitePi blockP) (F n)
      (hFmeas n)
    filter_upwards with ω
    exact hFbound n ω
  have hFfulleq : ∀ᵐ ω ∂P, Ffull ω =
      Real.exp (-(∫ x, f x ∂countablePoissonBlockN ω)) := by
    filter_upwards [hfi] with ω hω
    have heq := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hf0) hω.1
    simp only [Ffull]
    rw [← heq]
  have hlimit : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Ffull ω)) := by
    filter_upwards [hfi] with ω hω
    have hsum := hasSum_integral_measure hω
    have hpartial : Tendsto
        (fun n => ∫ x, f x ∂finitePrefixPoissonBlockN n ω) atTop
        (𝓝 (∫ x, f x ∂countablePoissonBlockN ω)) := by
      have hprefEq (n : ℕ) :
          ∫ x, f x ∂finitePrefixPoissonBlockN n ω =
            ∑ i ∈ Finset.range n, ∫ x, f x ∂finitePoissonBlockN (ω i) := by
        rw [finitePrefixPoissonBlockN, integral_finsetSum_measure]
        · exact Fin.sum_univ_eq_sum_range (fun i =>
            ∫ x, f x ∂finitePoissonBlockN (ω i)) n
        · intro i hi
          exact integrable_finitePointMeasure_aux _ f hf
      convert hsum.tendsto_sum_nat using 1
      · funext n
        exact hprefEq n
      · simp [countablePoissonBlockN]
    have hnegative := hpartial.neg
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hnegative
    have hprefixInt : ∀ n, Integrable f (finitePrefixPoissonBlockN n ω) := by
      intro n
      exact integrable_finitePrefixPoissonBlockN n ω f hf
    have hprefixEq (n : ℕ) :
        F n ω = Real.exp (-(∫ x, f x ∂finitePrefixPoissonBlockN n ω)) := by
      dsimp [F]
      rw [← integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall hf0) hf.aestronglyMeasurable]
    have hfullEq : Ffull ω =
        Real.exp (-(∫ x, f x ∂countablePoissonBlockN ω)) := by
      dsimp [Ffull]
      rw [← integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall hf0) hf.aestronglyMeasurable]
    have hseq : (fun n => F n ω) =
        fun n => Real.exp (-(∫ x, f x ∂finitePrefixPoissonBlockN n ω)) :=
      funext hprefixEq
    rw [hseq]
    rw [hfullEq]
    change Tendsto (Real.exp ∘ (fun n => -(∫ x, f x ∂finitePrefixPoissonBlockN n ω)))
      atTop (𝓝 (Real.exp (-(∫ x, f x ∂countablePoissonBlockN ω))))
    simpa only [Function.comp_apply] using hexp
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_countablePoissonBlockProbability r ν
  have hOneInt : Integrable (fun _ : ℕ → (ℕ → α) × ℕ => (1 : ℝ)) P :=
    @integrable_bounded_probability_aux _ _ P hP _ measurable_const
      (by filter_upwards with ω; simp)
  have hDCT := tendsto_integral_of_dominated_convergence
    (fun _ : ℕ → (ℕ → α) × ℕ => (1 : ℝ))
    (fun n => (hFmeas n).aestronglyMeasurable)
    hOneInt
    (by intro n; filter_upwards with ω; exact hFbound n ω) hlimit
  have hfinite : ∀ n, ∫ ω, F n ω ∂P = Real.exp
      (-(∑ i : Fin n, (r i : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂ν i))) := by
    intro n
    calc
      _ = ∫ ω, Real.exp (-(∫ x, f x ∂(∑ i : Fin n, finitePoissonBlockN (ω i)))) ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        change Real.exp (-((∫⁻ x, ENNReal.ofReal (f x)
          ∂(∑ i : Fin n, finitePoissonBlockN (ω i))).toReal)) = _
        rw [← integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall hf0) hf.aestronglyMeasurable]
      _ = Real.exp (-(∑ i : Fin n, (r i : ℝ) *
          (1 - ∫ x, Real.exp (-f x) ∂ν i))) := by
        rw [countablePoissonBlocks_finitePrefix_laplace r ν n f hf hf0]
        congr 1
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hsumB := hb.hasSum.tendsto_sum_nat
  have hnegB := hsumB.neg
  have hexpB := Real.continuous_exp.continuousAt.tendsto.comp hnegB
  have hsumEq (n : ℕ) :
      (∑ i : Fin n, (r i : ℝ) * (1 - ∫ x, Real.exp (-f x) ∂ν i)) =
        ∑ i ∈ Finset.range n, (r i : ℝ) * (1 - ∫ x, Real.exp (-f x) ∂ν i) :=
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (r i : ℝ) * (1 - ∫ x, Real.exp (-f x) ∂ν i)) n
  have hfiniteRange : ∀ n, ∫ ω, F n ω ∂P = Real.exp
      (-(∑ i ∈ Finset.range n, (r i : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂ν i))) := by
    intro n
    rw [hfinite n, hsumEq n]
  have htarget : Tendsto (fun n => Real.exp
      (-(∑ i : Fin n, (r i : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂ν i)))) atTop
      (𝓝 (Real.exp (-(∑' i, (r i : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂ν i))))) := by
    have hfun : (fun n => Real.exp
        (-(∑ i : Fin n, (r i : ℝ) *
          (1 - ∫ x, Real.exp (-f x) ∂ν i)))) =
        (fun n => Real.exp (-(∑ i ∈ Finset.range n, (r i : ℝ) *
          (1 - ∫ x, Real.exp (-f x) ∂ν i)))) := by
      funext n
      rw [hsumEq]
    rw [hfun]
    exact hexpB
  have hlimInt : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop
      (𝓝 (∫ ω, Ffull ω ∂P)) := hDCT
  have heqLimit : ∫ ω, Ffull ω ∂P = Real.exp
      (-(∑' i, (r i : ℝ) *
        (1 - ∫ x, Real.exp (-f x) ∂ν i))) := by
    apply tendsto_nhds_unique hlimInt
    convert htarget using 1
    funext n
    exact hfinite n
  rw [← heqLimit]
  apply integral_congr_ae
  filter_upwards [hFfulleq] with ω hω
  exact hω.symm


end LISPowerLaw.Proofs.PoissonRM

end
