module

public import LISPowerLaw.Proofs.PoissonMarking.Base

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonMarking

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

theorem summable_dirac_values_of_integrable {ι α : Type*} [Countable ι]
    [MeasurableSpace α] (u : ι → α) (g : α → ℝ) (hg_meas : Measurable g)
    (hg : Integrable g (Measure.sum fun i : ι => Measure.dirac (u i))) :
    Summable (fun i => ‖g (u i)‖) := by
  have hsum := hg.summable_integral
  convert hsum using 1
  funext i
  rw [integral_dirac' _ _ (hg_meas.stronglyMeasurable.norm)]

theorem summable_indicator_values_of_integrable_dirac {α : Type*} [MeasurableSpace α]
    (S : Set ℕ) (u : ℕ → α) (g : α → ℝ) (hg_meas : Measurable g)
    (hg0 : ∀ a, 0 ≤ g a)
    (hg : Integrable g (Measure.sum fun n : {j // j ∈ S} => Measure.dirac (u n))) :
    Summable (S.indicator (fun n => g (u n))) := by
  have hsub : Summable (fun n : {j // j ∈ S} => g (u n)) := by
    have hnorm := summable_dirac_values_of_integrable (fun n : {j // j ∈ S} => u n)
      g hg_meas hg
    convert hnorm using 1
    funext n
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 (u n))]
  exact (summable_subtype_iff_indicator (s := S)).mp hsub
open Classical in
theorem integral_marked_sum_eq_tsum {α β M : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace M] (b : β) (J : β → Set ℕ)
    (x : ℕ → β → α) (s : ℕ → M) (f : α × M → ℝ) (hf : Measurable f)
    (hfi : Integrable f (Measure.sum fun j : J b => Measure.dirac (x j b, s j))) :
    ∫ z, f z ∂(Measure.sum fun j : J b => Measure.dirac (x j b, s j)) =
      ∑' n : ℕ, (J b).indicator (fun n => f (x n b, s n)) n := by
  rw [integral_sum_measure hfi]
  simp_rw [integral_dirac' _ _ hf.stronglyMeasurable]
  calc
    ∑' j : J b, f (x j b, s j) =
        ∑' n : ℕ, (J b).indicator (fun n => f (x n b, s n)) n :=
      tsum_subtype (J b) (fun n => f (x n b, s n))

theorem integral_unmarked_sum_eq_tsum {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (b : β) (J : β → Set ℕ) (x : ℕ → β → α)
    (g : α → ℝ) (hg : Measurable g)
    (hgi : Integrable g (Measure.sum fun j : J b => Measure.dirac (x j b))) :
    ∫ a, g a ∂(Measure.sum fun j : J b => Measure.dirac (x j b)) =
      ∑' n : ℕ, (J b).indicator (fun n => g (x n b)) n := by
  rw [integral_sum_measure hgi]
  simp_rw [integral_dirac' _ _ hg.stronglyMeasurable]
  exact tsum_subtype (J b) (fun n => g (x n b))

theorem real_tsum_eq_toReal_ennreal_tsum {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) :
    (∑' n, f n) = (∑' n, ENNReal.ofReal (f n)).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  simp [ENNReal.toReal_ofReal (hf0 n)]

private theorem integrable_bounded_of_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hP : IsProbabilityMeasure P) (f : Ω → ℝ)
    (hf : Measurable f) (hbound : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) : Integrable f P :=
  @LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux Ω _ P hP f hf hbound

private theorem ae_summable_marked_costs {Ω α β M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M] {P : Measure Ω}
    {μ : Measure α} [SigmaFinite μ] [IsProbabilityMeasure P]
    (κ : Measure M) [IsProbabilityMeasure κ]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j))
    (h0 : IsLaplacePRM
      (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) P μ)
    (f : α × M → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f (μ.prod κ)) :
    ∀ᵐ b ∂(P.map Y), ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => κ),
      Summable ((J b).indicator (fun n => f (x n b, w n))) := by
  classical
  let F : α × M → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
  let V : β × (ℕ → M) → ℝ≥0∞ := fun z =>
    ∑' n, if n ∈ J z.1 then F (x n z.1, z.2 n) else 0
  let Φ : β × (ℕ → M) × (ℕ → M) → ℝ≥0∞ := fun z => V (z.1, z.2.1)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hV : Measurable V := by
    apply Measurable.tsum
    intro n
    apply Measurable.ite ((hJ n).preimage measurable_fst)
    · exact hF.comp (((hx n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd))
    · exact measurable_const
  have hΦ : Measurable Φ := hV.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hmarked := lintegral_marked_measure_eq_prod κ Y hY s hs hYs J hJ x hx h0 F hF
  have hpoint (ω : Ω) :
      ∫⁻ z, F z ∂(Measure.sum fun j : J (Y ω) =>
        Measure.dirac (x j (Y ω), s ω j)) =
      V (Y ω, s ω) := by
    simp only [V]
    rw [MeasureTheory.lintegral_sum_measure]
    simp_rw [lintegral_dirac' _ hF]
    exact tsum_subtype (J (Y ω)) (fun n => F (x n (Y ω), s ω n))
  have hfinite : ∫⁻ z, F z ∂(μ.prod κ) ≠ ∞ := by
    have hfi' := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hf0)).mp hfi.2
    exact ne_of_lt (by simpa [F] using hfi')
  have hfinitePair :
      ∫⁻ b, ∫⁻ w, V (b, w) ∂(Measure.infinitePi fun _ : ℕ => κ) ∂(P.map Y) ≠ ∞ := by
    have hReindex := lintegral_reindex_infinitePi κ Y hY s hs hYs
      (fun _ => id) (fun _ => Function.injective_id) (fun _ => measurable_const)
      (fun _ => ∅) (by simp) (by intro b; simp) (Classical.choice
        (nonempty_of_isProbabilityMeasure κ)) Φ hΦ
    have hleft :
        ∫⁻ ω, V (Y ω, s ω) ∂P = ∫⁻ z, F z ∂(μ.prod κ) := by
      calc
        ∫⁻ ω, V (Y ω, s ω) ∂P =
            ∫⁻ ω, ∫⁻ z, F z ∂(Measure.sum fun j : J (Y ω) =>
              Measure.dirac (x j (Y ω), s ω j)) ∂P := by
                apply lintegral_congr
                exact fun ω => (hpoint ω).symm
        _ = ∫⁻ z, F z ∂(μ.prod κ) := hmarked
    have hright :
        ∫⁻ b, ∫⁻ w, V (b, w) ∂(Measure.infinitePi fun _ : ℕ => κ) ∂(P.map Y) =
          ∫⁻ ω, V (Y ω, s ω) ∂P := by
      have hReindex' :
          ∫⁻ ω, V (Y ω, s ω) ∂P =
            ∫⁻ ω, ∫⁻ w, V (Y ω, w) ∂(Measure.infinitePi fun _ : ℕ => κ) ∂P := by
        simpa [Φ, V] using hReindex
      have hQ : Measurable (fun b => ∫⁻ w, V (b, w)
          ∂(Measure.infinitePi fun _ : ℕ => κ)) := hV.lintegral_prod_right'
      calc
        _ = ∫⁻ ω, ∫⁻ w, V (Y ω, w)
              ∂(Measure.infinitePi fun _ : ℕ => κ) ∂P := by
                rw [MeasureTheory.lintegral_map' hQ.aemeasurable hY.aemeasurable]
        _ = ∫⁻ ω, V (Y ω, s ω) ∂P := hReindex'.symm
    rw [hright, hleft]
    exact hfinite
  have hVmeas : Measurable V := hV
  have hprodEq :
      ∫⁻ b, ∫⁻ w, V (b, w) ∂(Measure.infinitePi fun _ : ℕ => κ) ∂(P.map Y) =
        ∫⁻ z, V z ∂((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) :=
    (MeasureTheory.lintegral_prod V hV.aemeasurable).symm
  have hfiniteProd :
      ∫⁻ z, V z ∂((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) ≠ ∞ := by
    rw [← hprodEq]
    exact hfinitePair
  have hpairAEMeas : AEMeasurable (fun z : β × (ℕ → M) => V z) ((P.map Y).prod
      (Measure.infinitePi fun _ : ℕ => κ)) := hVmeas.aemeasurable
  have hprodFinite : ∀ᵐ z ∂((P.map Y).prod
      (Measure.infinitePi fun _ : ℕ => κ)), V z ≠ ∞ := by
    filter_upwards [ae_lt_top' hpairAEMeas hfiniteProd] with z hz
    exact hz.ne
  have hsections := MeasureTheory.Measure.ae_ae_of_ae_prod hprodFinite
  filter_upwards [hsections] with b hb
  filter_upwards [hb] with w hw
  have hsumE : Summable (fun n => (if n ∈ J b then F (x n b, w n) else 0).toReal) :=
    ENNReal.summable_toReal hw
  have hsumR : Summable ((J b).indicator (fun n => f (x n b, w n))) := by
    convert hsumE using 1
    funext n
    by_cases hn : n ∈ J b
    · simp [F, hn, ENNReal.toReal_ofReal (hf0 (x n b, w n))]
    · simp [hn]
  exact hsumR

theorem aemeasurable_marked_laplace {Ω α β M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M] {P : Measure Ω}
    {μ : Measure α} [SigmaFinite μ] [IsProbabilityMeasure P]
    (κ : Measure M) [IsProbabilityMeasure κ]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j))
    (h0 : IsLaplacePRM
      (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) P μ)
    (f : α × M → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f (μ.prod κ)) :
    AEMeasurable (fun ω => Real.exp (-∫ z, f z ∂(Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)))) P := by
  let N : Ω → Measure (α × M) := fun ω =>
    Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω), s ω j)
  let F : α × M → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
  let L : Measure (α × M) → ℝ≥0∞ := fun ν => ∫⁻ z, F z ∂ν
  let G : Measure (α × M) → ℝ := fun ν => Real.exp (-(L ν).toReal)
  have hNm : AEMeasurable N P := aemeasurable_marked_sum κ Y hY s hs J hJ x hx
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hL : Measurable L := MeasureTheory.Measure.measurable_lintegral hF
  have hG : Measurable G := by
    dsimp [G]
    exact Real.measurable_exp.comp (measurable_neg.comp (ENNReal.measurable_toReal.comp hL))
  have hInt := ae_integrable_marked_of_integrable κ Y hY s hs hYs J hJ x hx h0 hf hf0 hfi
  have hEq : (fun ω => Real.exp (-∫ z, f z ∂N ω)) =ᵐ[P] fun ω => G (N ω) := by
    filter_upwards [hInt] with ω hω
    have hreal : ENNReal.ofReal (∫ z, f z ∂N ω) = L (N ω) := by
      exact ofReal_integral_eq_lintegral_ofReal hω
        (Filter.Eventually.of_forall hf0)
    have hnonneg : 0 ≤ ∫ z, f z ∂N ω := integral_nonneg fun z => hf0 z
    dsimp [G]
    rw [← hreal, ENNReal.toReal_ofReal hnonneg]
  have hGm : AEMeasurable (fun ω => G (N ω)) P := hG.comp_aemeasurable hNm
  exact hGm.congr hEq.symm

theorem isLaplacePRM_mark_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M]
    {μ : Measure α} [SigmaFinite μ] (κ : Measure M) [IsProbabilityMeasure κ]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j))
    (h0 : IsLaplacePRM
      (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) P μ) :
    IsLaplacePRM (fun ω => Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)) P (μ.prod κ) := by
  classical
  rcases h0 with ⟨hP, hLap⟩
  refine ⟨hP, ?_⟩
  intro f hf hf0 hfi
  have hmarkedInt := ae_integrable_marked_of_integrable κ Y hY s hs hYs J hJ x hx
    ⟨hP, hLap⟩ hf hf0 hfi
  have hmarkedMeas := @aemeasurable_marked_laplace Ω α β M _ _ _ _ P μ _ hP κ inferInstance
    Y hY s hs hYs J hJ x hx ⟨hP, hLap⟩ f hf hf0 hfi
  refine ⟨hmarkedInt, hmarkedMeas, ?_⟩
  let g : α → ℝ := fun a => -Real.log (∫ m, Real.exp (-f (a, m)) ∂κ)
  have hgProps : Measurable g ∧ (∀ a, 0 ≤ g a) ∧ Integrable g μ ∧
      Integrable (fun z => 1 - Real.exp (-f z)) (μ.prod κ) ∧
      ∫ a, 1 - Real.exp (-g a) ∂μ =
        ∫ z, 1 - Real.exp (-f z) ∂(μ.prod κ) := by
    simpa [g] using marked_laplace_exponent κ f hf hf0 hfi
  rcases hgProps with ⟨hg, hg0, hgi, hdi, hdefect⟩
  let N₀ : Ω → Measure α := fun ω =>
    Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))
  let Nβ : β → Measure α := fun b => Measure.sum fun j : J b => Measure.dirac (x j b)
  have hN₀m : Measurable N₀ := measurable_unmarked_sum Y hY J hJ x hx
  have hNβm : Measurable Nβ := measurable_unmarked_sum id measurable_id J hJ x hx
  have hNmap : P.map N₀ = (P.map Y).map Nβ := by
    calc
      P.map N₀ = P.map (Nβ ∘ Y) := by rfl
      _ = (P.map Y).map Nβ := (Measure.map_map hNβm hY).symm
  have h0β := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.of_map_eq
    (⟨hP, hLap⟩ : IsLaplacePRM N₀ P μ)
    hN₀m.aemeasurable hNβm.aemeasurable hNmap.symm
  rcases h0β with ⟨hPβ, hLapβ⟩
  have hBaseData := hLapβ g hg hg0 hgi
  have hBaseInt := hBaseData.1
  have hBaseExp := hBaseData.2.2
  have hGsum : ∀ᵐ b ∂(P.map Y),
      Summable ((J b).indicator (fun n => g (x n b))) := by
    filter_upwards [hBaseInt] with b hb
    exact summable_indicator_values_of_integrable_dirac (J b)
      (fun n => x n b) g hg hg0 hb
  have hCostPair := @ae_summable_marked_costs Ω α β M _ _ _ _ P μ _ hP κ inferInstance
    Y hY s hs hYs J hJ x hx ⟨hP, hLap⟩ f hf hf0 hfi
  let F : α × M → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
  let V : β × (ℕ → M) → ℝ≥0∞ := fun z =>
    ∑' n, if n ∈ J z.1 then F (x n z.1, z.2 n) else 0
  let H : β × (ℕ → M) → ℝ := fun z => Real.exp (-(V z).toReal)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hV : Measurable V := by
    apply Measurable.tsum
    intro n
    apply Measurable.ite ((hJ n).preimage measurable_fst)
    · exact hF.comp (((hx n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd))
    · exact measurable_const
  have hH : Measurable H := by
    dsimp [H]
    exact Real.measurable_exp.comp (measurable_neg.comp
      (ENNReal.measurable_toReal.comp hV))
  have hPprod : IsProbabilityMeasure ((P.map Y).prod
      (Measure.infinitePi fun _ : ℕ => κ)) :=
    @MeasureTheory.Measure.prod.instIsProbabilityMeasure β (ℕ → M) _ _
      (P.map Y) (Measure.infinitePi fun _ : ℕ => κ) hPβ inferInstance
  have hHbound : ∀ᵐ z ∂((P.map Y).prod
      (Measure.infinitePi fun _ : ℕ => κ)), ‖H z‖ ≤ 1 := by
    filter_upwards with z
    dsimp [H]
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ENNReal.toReal_nonneg))
  have hHint : Integrable H ((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) :=
    integrable_bounded_of_probability _ hPprod H hH hHbound
  have hSumP : ∀ᵐ ω ∂P, Summable ((J (Y ω)).indicator
      (fun n => f (x n (Y ω), s ω n))) := by
    filter_upwards [hmarkedInt] with ω hω
    exact summable_indicator_values_of_integrable_dirac (J (Y ω))
      (fun n => (x n (Y ω), s ω n)) f hf hf0 hω
  have hMarkedExpEq : (fun ω => Real.exp (-∫ z, f z ∂Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j))) =ᵐ[P] fun ω => H (Y ω, s ω) := by
    filter_upwards [hmarkedInt, hSumP] with ω hω hsum
    have hval := integral_marked_sum_eq_tsum (Y ω) J x (fun j => s ω j) f hf hω
    have hnonneg : ∀ n, 0 ≤ (J (Y ω)).indicator
        (fun n => f (x n (Y ω), s ω n)) n := by
      intro n
      by_cases hn : n ∈ J (Y ω)
      · simp [hn, hf0]
      · simp [hn]
    have htsum := real_tsum_eq_toReal_ennreal_tsum hnonneg
    have hVeq : ∑' n, ENNReal.ofReal
        ((J (Y ω)).indicator (fun n => f (x n (Y ω), s ω n)) n) = V (Y ω, s ω) := by
      simp only [V]
      apply tsum_congr
      intro n
      by_cases hn : n ∈ J (Y ω) <;> simp [F, hn]
    rw [hval, htsum, hVeq]
  have hPair := @hasLaw_pair_of_indep Ω _ P β M _ _ κ inferInstance hP Y hY s hs hYs
  have hMarkExpect :
      ∫ ω, Real.exp (-∫ z, f z ∂Measure.sum fun j : J (Y ω) =>
        Measure.dirac (x j (Y ω), s ω j)) ∂P =
      ∫ z, H z ∂((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) := by
    calc
      _ = ∫ ω, H (Y ω, s ω) ∂P := integral_congr_ae hMarkedExpEq
      _ = ∫ z, H z ∂((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) := by
        rw [← MeasureTheory.integral_map hPair.aemeasurable hH.aestronglyMeasurable,
          hPair.map_eq]
  have hConditionalBase : ∀ᵐ b ∂(P.map Y),
      ∫ w, H (b, w) ∂(Measure.infinitePi fun _ : ℕ => κ) =
        Real.exp (-∫ a, g a ∂Nβ b) := by
    filter_upwards [hBaseInt, hGsum, hCostPair] with b hgb hgs hcost
    let fn : ℕ → M → ℝ := fun n m => if n ∈ J b then f (x n b, m) else 0
    have hfnMeas : ∀ n, Measurable (fn n) := by
      intro n
      by_cases hn : n ∈ J b
      · have hsec : Measurable (fun m : M => f (x n b, m)) := by
          convert hf.comp (measurable_const.prodMk measurable_id) using 1
          rfl
        simpa [fn, hn] using hsec
      · simp [fn, hn]
    have hfn0 : ∀ n m, 0 ≤ fn n m := by
      intro n m
      dsimp [fn]
      split_ifs with hn
      · exact hf0 _
      · exact le_of_eq rfl
    have hfnCost : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => κ),
        Summable (fun n => fn n (w n)) := by
      filter_upwards [hcost] with w hw
      convert hw using 1
      funext n
      by_cases hn : n ∈ J b <;> simp [fn, hn]
    have hfnG : Summable (fun n => if n ∈ J b then g (x n b) else 0) := by
      convert hgs using 1
      funext n
      by_cases hn : n ∈ J b <;> simp [hn]
    have hq (n : ℕ) :
        -Real.log (∫ m, Real.exp (-fn n m) ∂κ) =
          if n ∈ J b then g (x n b) else 0 := by
      by_cases hn : n ∈ J b <;> simp [fn, hn, g]
    have hfnQ : Summable (fun n => -Real.log (∫ m, Real.exp (-fn n m) ∂κ)) := by
      convert hfnG using 1
      exact funext hq
    have hraw := integral_infinitePi_tsum_laplace κ fn hfnMeas hfn0 hfnCost hfnQ
    have hHae : (fun w : ℕ → M => H (b, w)) =ᵐ[Measure.infinitePi fun _ : ℕ => κ]
        fun w => Real.exp (-∑' n, fn n (w n)) := by
      filter_upwards [hfnCost] with w hw
      have htsum := real_tsum_eq_toReal_ennreal_tsum
        (fun n => hfn0 n (w n))
      have hVeq : ∑' n, ENNReal.ofReal (fn n (w n)) = V (b, w) := by
        simp only [V]
        apply tsum_congr
        intro n
        by_cases hn : n ∈ J b <;> simp [fn, F, hn]
      simp only [H]
      rw [← hVeq, ← htsum]
    have hcond :
        ∫ w, H (b, w) ∂(Measure.infinitePi fun _ : ℕ => κ) =
          Real.exp (-∑' n, if n ∈ J b then g (x n b) else 0) := by
      calc
        _ = ∫ w, Real.exp (-∑' n, fn n (w n))
              ∂(Measure.infinitePi fun _ : ℕ => κ) := integral_congr_ae hHae
        _ = Real.exp (-∑' n, -Real.log (∫ m, Real.exp (-fn n m) ∂κ)) := hraw
        _ = Real.exp (-∑' n, if n ∈ J b then g (x n b) else 0) := by
          congr 1
          exact congrArg Neg.neg (tsum_congr hq)
    have hbaseSum := integral_unmarked_sum_eq_tsum b J x g hg hgb
    have hbaseInd : ∀ n, (J b).indicator (fun n => g (x n b)) n =
        if n ∈ J b then g (x n b) else 0 := by
      intro n
      by_cases hn : n ∈ J b <;> simp [hn]
    have hsumEq : (∑' n, if n ∈ J b then g (x n b) else 0) =
        ∫ a, g a ∂Nβ b := by
      calc
        (∑' n, if n ∈ J b then g (x n b) else 0) =
            ∑' n, (J b).indicator (fun n => g (x n b)) n :=
          tsum_congr fun n => (hbaseInd n).symm
        _ = ∫ a, g a ∂Nβ b := hbaseSum.symm
    rw [hcond, hsumEq]
  calc
    ∫ ω, Real.exp (-∫ z, f z ∂Measure.sum fun j : J (Y ω) =>
        Measure.dirac (x j (Y ω), s ω j)) ∂P =
      ∫ z, H z ∂((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) := hMarkExpect
    _ = ∫ b, ∫ w, H (b, w) ∂(Measure.infinitePi fun _ : ℕ => κ) ∂(P.map Y) :=
      MeasureTheory.integral_prod H hHint
    _ = ∫ b, Real.exp (-∫ a, g a ∂Nβ b) ∂(P.map Y) :=
      integral_congr_ae hConditionalBase
    _ = Real.exp (-∫ a, 1 - Real.exp (-g a) ∂μ) := hBaseExp
    _ = Real.exp (-∫ z, 1 - Real.exp (-f z) ∂(μ.prod κ)) := by rw [hdefect]

end LISPowerLaw.Proofs.PoissonMarking
