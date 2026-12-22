module

public import LISPowerLaw.Proofs.Regularity.BrownianAtoms
public import LISPowerLaw.Proofs.Regularity.Measurability
public import LISPowerLaw.Proofs.Regularity.BrownianBridge
public import LISPowerLaw.Proofs.Regularity.BrownianMinima
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion

/-! First-measure and dyadic-event lemmas for the Brownian germ argument. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LISPowerLaw.Proofs.Regularity

noncomputable section

/-- If every set in a sequence has measure at least `p`, then its limsup also has measure at
least `p` on a probability space. -/
theorem measure_iInter_iUnion_ge_of_uniform_lower_bound {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : ℕ → Set Ω) (hs : ∀ n, NullMeasurableSet (s n) P) {p : ℝ≥0∞}
    (hp : ∀ᶠ n : ℕ in atTop, p ≤ P (s n)) :
    p ≤ P (⋂ N : ℕ, ⋃ n ∈ Set.Ici N, s n) := by
  let U : ℕ → Set Ω := fun N => ⋃ n ∈ Set.Ici N, s n
  have hUmeas (N : ℕ) : NullMeasurableSet (U N) P := by
    exact NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hs n
  have hUanti : Antitone U := by
    intro i j hij x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨n, hn, hxn⟩
    exact Set.mem_iUnion₂.mpr ⟨n, le_trans hij hn, hxn⟩
  have hfin : ∃ N, P (U N) ≠ ∞ := ⟨0, measure_ne_top P (U 0)⟩
  have hlim := tendsto_measure_iInter_atTop hUmeas hUanti hfin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hp
  have hbound (N : ℕ) : p ≤ P (U N) := by
    let n := max N N₀
    apply le_trans (hN₀ n (le_max_right _ _))
    apply measure_mono
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨n, (show n ∈ Set.Ici N from le_max_left N N₀), hx⟩
  have hev : ∀ᶠ N : ℕ in atTop, p ≤ P (U N) := Eventually.of_forall hbound
  have hresult := ge_of_tendsto hlim hev
  exact hresult

/-- At fixed positive base time, Brownian increments fall below each linear barrier at
infinitely many dyadic scales with positive probability. This is the positive-probability input to
the Kolmogorov zero-one step. -/
theorem brownian_dyadic_linear_drops_positive_measure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ∃ p : ℝ≥0∞, 0 < p ∧
      p ≤ P (⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
        {ω | W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω <
          -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}) := by
  obtain ⟨p, δ, hp, hδ, hprob⟩ := brownian_increment_small_time_tail_lower_bound hW u K hK
  let h : ℕ → ℝ≥0 := fun n => (1 / 2 : ℝ≥0) ^ n
  have htend : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0) := by
    have hpow := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0) < 1)
    exact NNReal.tendsto_coe.2 hpow
  have hevsmall : ∀ᶠ n : ℕ in atTop, (h n : ℝ) < δ :=
    htend.eventually (eventually_lt_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevsmall
  let A : ℕ → Set Ω := fun n =>
    {ω | W (u + h n) ω - W u ω < -K * (h n : ℝ)}
  have hAmeas (n : ℕ) : NullMeasurableSet (A n) P := by
    have hshift := hW.toIsPreBrownianReal.shift u
    exact (hshift.hasLaw_eval (h n)).aemeasurable.nullMeasurableSet_preimage
      measurableSet_Iio
  have hAlower : ∀ᶠ n : ℕ in atTop, p ≤ P (A n) := by
    filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hN n hn⟩] with n hn
    exact hprob (h n) (by positivity) hn
  have hlim := measure_iInter_iUnion_ge_of_uniform_lower_bound A hAmeas hAlower
  exact ⟨p, hp, hlim⟩

/-- The Brownian increments on the shrinking dyadic shells to the right of a fixed time are
independent. The finite proof reverses each finite shell family onto an increasing time grid. -/
theorem brownian_shrinking_dyadic_blocks_iIndepFun {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : ℝ≥0) :
    iIndepFun (fun n ω =>
      W (u + (1 / 2 : ℝ≥0) ^ n) ω - W (u + (1 / 2 : ℝ≥0) ^ (n + 1)) ω) P := by
  rw [iIndepFun_iff_finset]
  intro s
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact iIndepFun.of_subsingleton
  let M := s.max' hs
  let τ : Fin (M + 2) → ℝ≥0 := fun i => u + (1 / 2 : ℝ≥0) ^ (M + 1 - i.val)
  have hτ : Monotone τ := by
    intro i j hij
    dsimp [τ]
    apply add_le_add_right
    apply pow_le_pow_right_of_le_one (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    omega
  have hinc := hW.toIsPreBrownianReal.hasIndepIncrements (M + 1) τ hτ
  let g : s → Fin (M + 1) := fun x => ⟨M - x.val, by omega⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hv := congrArg Fin.val hxy
    dsimp [g] at hv
    have hx : x.val ≤ M := s.le_max' x.val x.property
    have hy : y.val ≤ M := s.le_max' y.val y.property
    omega
  convert (iIndepFun.precomp (g := g) hg hinc) using 1
  ext i ω
  dsimp [g, τ]
  have hi : i.val ≤ M := s.le_max' i.val i.property
  have hpow₁ : M + 1 - (M - i.val + 1) = i.val := by omega
  have hpow₂ : M + 1 - (M - i.val) = i.val + 1 := by omega
  rw [hpow₁, hpow₂]
def brownianDyadicBlock {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (u : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  W (u + (1 / 2 : ℝ≥0) ^ n) ω - W (u + (1 / 2 : ℝ≥0) ^ (n + 1)) ω

noncomputable def brownianDyadicBlockMeasurableVersion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0)
    (n : ℕ) : Ω → ℝ :=
  ((hW.toIsPreBrownianReal.aemeasurable (u + (1 / 2 : ℝ≥0) ^ n)).sub
    (hW.toIsPreBrownianReal.aemeasurable (u + (1 / 2 : ℝ≥0) ^ (n + 1)))).mk

theorem measurable_brownianDyadicBlockMeasurableVersion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0)
    (n : ℕ) : Measurable (brownianDyadicBlockMeasurableVersion hW u n) :=
  AEMeasurable.measurable_mk _

theorem ae_brownianDyadicBlockMeasurableVersion_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0)
    (n : ℕ) : ∀ᵐ ω ∂P,
      brownianDyadicBlockMeasurableVersion hW u n ω = brownianDyadicBlock W u n ω := by
  exact ((hW.toIsPreBrownianReal.aemeasurable (u + (1 / 2 : ℝ≥0) ^ n)).sub
    (hW.toIsPreBrownianReal.aemeasurable (u + (1 / 2 : ℝ≥0) ^ (n + 1)))).ae_eq_mk.symm

theorem brownianDyadicBlockMeasurableVersions_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : ℝ≥0) :
    iIndepFun (fun n => brownianDyadicBlockMeasurableVersion hW u n) P := by
  refine iIndepFun.congr (fun n => ?_)
    (brownian_shrinking_dyadic_blocks_iIndepFun hW u)
  filter_upwards [ae_brownianDyadicBlockMeasurableVersion_eq hW u n] with ω hω
  exact hω.symm

theorem brownianDyadicBlockMeasurableVersions_iIndep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : ℝ≥0) :
    iIndep (fun n => MeasurableSpace.comap
      (brownianDyadicBlockMeasurableVersion hW u n) (borel ℝ)) P := by
  exact (brownianDyadicBlockMeasurableVersions_iIndepFun hW u).iIndep

theorem brownianDyadicBlockMeasurableVersions_le_ambient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) :
    ∀ n, MeasurableSpace.comap (brownianDyadicBlockMeasurableVersion hW u n)
      (borel ℝ) ≤ (inferInstance : MeasurableSpace Ω) := by
  intro n
  exact (measurable_brownianDyadicBlockMeasurableVersion hW u n).comap_le

def brownianDyadicBlockPartialSum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range m, X (n + k) ω

def brownianDyadicBlockTailSum {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  limUnder atTop (fun m => brownianDyadicBlockPartialSum X n m ω)

/-- The limit of block sums starting at scale `n` is measurable with respect to the σ-algebra
generated by blocks at scale `n` and finer. -/
theorem stronglyMeasurable_brownianDyadicBlockTailSum {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (N n : ℕ) (hN : N ≤ n) :
    StronglyMeasurable[⨆ j ∈ Set.Ici N,
      MeasurableSpace.comap (X j) (borel ℝ)]
      (brownianDyadicBlockTailSum X n) := by
  let mN : MeasurableSpace Ω := ⨆ j ∈ Set.Ici N,
    MeasurableSpace.comap (X j) (borel ℝ)
  have hblock (j : ℕ) (hj : N ≤ j) : Measurable[mN] (X j) := by
    apply Measurable.of_comap_le
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  have hpartial (m : ℕ) : Measurable[mN] (brownianDyadicBlockPartialSum X n m) := by
    unfold brownianDyadicBlockPartialSum
    exact Finset.measurable_sum _ fun k hk => hblock (n + k) (by omega)
  have hstrong (m : ℕ) : StronglyMeasurable[mN]
      (brownianDyadicBlockPartialSum X n m) := (hpartial m).stronglyMeasurable
  change StronglyMeasurable[mN]
    (fun ω => limUnder atTop (fun m => brownianDyadicBlockPartialSum X n m ω))
  exact StronglyMeasurable.limUnder hstrong

/-- The event that the block-series tail falls below a linear barrier infinitely often belongs
to the tail σ-algebra of the independent dyadic blocks. -/
theorem measurableSet_brownianDyadicBlockTailSum_limsup {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (K : ℝ) :
    MeasurableSet[limsup
      (fun n => MeasurableSpace.comap (X n) (borel ℝ)) atTop]
      (⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
        {ω | brownianDyadicBlockTailSum X n ω <
          -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}) := by
  let σ : ℕ → MeasurableSpace Ω := fun n =>
    MeasurableSpace.comap (X n) (borel ℝ)
  let A : ℕ → Set Ω := fun n =>
    {ω | brownianDyadicBlockTailSum X n ω < -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}
  rw [limsup_eq_iInf_iSup_of_nat]
  rw [MeasurableSpace.measurableSet_iInf]
  intro N
  let σN : MeasurableSpace Ω := ⨆ n ∈ Set.Ici N, σ n
  have hEq : (⋂ k : ℕ, ⋃ n ∈ Set.Ici (N + k), A n) =
      (⋂ k : ℕ, ⋃ n ∈ Set.Ici k, A n) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici]
    constructor
    · intro h k
      obtain ⟨n, hn, hω⟩ := h k
      exact ⟨n, le_trans (Nat.le_add_left k N) hn, hω⟩
    · intro h k
      obtain ⟨n, hn, hω⟩ := h (N + k)
      exact ⟨n, hn, hω⟩
  rw [← hEq]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro hn
  change N + k ≤ n at hn
  have hNn : N ≤ n := le_trans (Nat.le_add_right N k) hn
  have hmono : (⨆ j ∈ Set.Ici N,
      MeasurableSpace.comap (X j) (borel ℝ)) ≤ σN := by
    dsimp [σN, σ]
    exact le_rfl
  have hmeas : Measurable[σN] (brownianDyadicBlockTailSum X n) := by
    exact ((stronglyMeasurable_brownianDyadicBlockTailSum N n hNn).mono hmono).measurable
  exact measurableSet_Iio.preimage hmeas

/-- On continuous Brownian paths, the limit of the dyadic block sums is the corresponding
increment from the base time. -/
theorem ae_brownianDyadicBlockTailSum_eq_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (u : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂P,
      brownianDyadicBlockTailSum (fun j => brownianDyadicBlock W u j) n ω =
        W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω := by
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ≥0) ^ (n + m)) atTop (𝓝 0) := by
    convert (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (1 / 2 : ℝ≥0) < 1)).comp (tendsto_add_atTop_nat n) using 1
    funext m
    simp only [Function.comp_apply]
    exact congrArg (fun r : ℕ => (1 / 2 : ℝ≥0) ^ r) (Nat.add_comm n m)
  have htime : Tendsto (fun m : ℕ => u + (1 / 2 : ℝ≥0) ^ (n + m)) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.add hpow
  filter_upwards [hW.cont] with ω hω
  have htel (m : ℕ) : brownianDyadicBlockPartialSum
      (fun j => brownianDyadicBlock W u j) n m ω =
      W (u + (1 / 2 : ℝ≥0) ^ n) ω - W (u + (1 / 2 : ℝ≥0) ^ (n + m)) ω := by
    induction m with
    | zero => simp [brownianDyadicBlockPartialSum]
    | succ m ih =>
        change (∑ k ∈ Finset.range (m + 1), brownianDyadicBlock W u (n + k) ω) = _
        rw [Finset.sum_range_succ]
        change (∑ k ∈ Finset.range m, brownianDyadicBlock W u (n + k) ω) = _ at ih
        rw [ih, brownianDyadicBlock]
        simp only [Nat.add_assoc]
        ring
  have hlim : Tendsto (fun m : ℕ => brownianDyadicBlockPartialSum
      (fun j => brownianDyadicBlock W u j) n m ω)
      atTop (𝓝 (W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω)) := by
    have hval := hω.continuousAt.tendsto.comp htime
    have hdiff : Tendsto
        (fun m : ℕ => W (u + (1 / 2 : ℝ≥0) ^ n) ω -
          W (u + (1 / 2 : ℝ≥0) ^ (n + m)) ω)
        atTop (𝓝 (W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω)) :=
      tendsto_const_nhds.sub hval
    convert hdiff using 1
    funext m
    exact htel m
  exact hlim.limUnder_eq

theorem ae_brownianDyadicBlockMeasurableVersionTailSum_eq_increment {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂P,
      brownianDyadicBlockTailSum
        (brownianDyadicBlockMeasurableVersion hW u) n ω =
        W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω := by
  have hblocks : ∀ᵐ ω ∂P, ∀ j : ℕ,
      brownianDyadicBlockMeasurableVersion hW u j ω = brownianDyadicBlock W u j ω := by
    rw [ae_all_iff]
    exact fun j => ae_brownianDyadicBlockMeasurableVersion_eq hW u j
  have htail : ∀ᵐ ω ∂P,
      brownianDyadicBlockTailSum (brownianDyadicBlockMeasurableVersion hW u) n ω =
        brownianDyadicBlockTailSum (fun j => brownianDyadicBlock W u j) n ω := by
    filter_upwards [hblocks] with ω hω
    unfold brownianDyadicBlockTailSum
    congr 1
    funext m
    unfold brownianDyadicBlockPartialSum
    apply Finset.sum_congr rfl
    intro k hk
    exact hω (n + k)
  filter_upwards [htail, ae_brownianDyadicBlockTailSum_eq_increment hW u n] with ω h₁ h₂
  exact h₁.trans h₂
theorem brownian_dyadic_measurableVersion_tailSum_drops_positive_measure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ∃ p : ℝ≥0∞, 0 < p ∧
      p ≤ P (⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
        {ω | brownianDyadicBlockTailSum
          (brownianDyadicBlockMeasurableVersion hW u) n ω <
          -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}) := by
  obtain ⟨p, hp, hinc⟩ := brownian_dyadic_linear_drops_positive_measure hW u K hK
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
      brownianDyadicBlockTailSum
          (brownianDyadicBlockMeasurableVersion hW u) n ω =
        W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω := by
    rw [ae_all_iff]
    exact fun n => ae_brownianDyadicBlockMeasurableVersionTailSum_eq_increment hW u n
  let E₁ := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
    {ω | W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω <
      -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}
  let E₂ := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
    {ω | brownianDyadicBlockTailSum
      (brownianDyadicBlockMeasurableVersion hW u) n ω <
      -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}
  have hAE : E₁ =ᵐ[P] E₂ := by
    filter_upwards [hall] with ω hω
    simp only [E₁, E₂, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici]
    constructor
    · intro h N
      obtain ⟨n, hn, hdrop⟩ := h N
      exact ⟨n, hn, by simpa only [Set.mem_ofPred_eq, hω n] using hdrop⟩
    · intro h N
      obtain ⟨n, hn, hdrop⟩ := h N
      exact ⟨n, hn, by simpa only [Set.mem_ofPred_eq, hω n] using hdrop⟩
  have hmeasure : P E₁ = P E₂ := measure_congr hAE
  exact ⟨p, hp, hmeasure ▸ hinc⟩

/-- At each fixed base time, Brownian increments fall below every linear barrier infinitely often
almost surely along the dyadic scales. -/
theorem ae_brownian_dyadic_measurableVersion_tailSum_drops {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    P (⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
      {ω | brownianDyadicBlockTailSum
        (brownianDyadicBlockMeasurableVersion hW u) n ω <
        -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}) = 1 := by
  let X : ℕ → Ω → ℝ := brownianDyadicBlockMeasurableVersion hW u
  let σ : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (X n) (borel ℝ)
  let E := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
      {ω | brownianDyadicBlockTailSum X n ω <
        -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}
  have hindep : iIndep σ P := brownianDyadicBlockMeasurableVersions_iIndep hW u
  have hbound : ∀ n, σ n ≤ (inferInstance : MeasurableSpace Ω) :=
    brownianDyadicBlockMeasurableVersions_le_ambient hW u
  have htail : MeasurableSet[limsup σ atTop]
      E := by
    exact measurableSet_brownianDyadicBlockTailSum_limsup K
  obtain ⟨p, hp, hpos⟩ :=
    brownian_dyadic_measurableVersion_tailSum_drops_positive_measure hW u K hK
  have h01 : P E = 0 ∨ P E = 1 :=
    @ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop Ω ℕ σ
      (inferInstance : MeasurableSpace Ω) P _ _ _ hbound hindep E htail
  rcases h01 with hzero | hone
  · have : P E ≠ 0 := ne_of_gt (lt_of_lt_of_le hp hpos)
    exact (this hzero).elim
  · exact hone

/-- In the original Brownian process, a fixed-time right increment falls below each linear
barrier at infinitely many dyadic scales almost surely. -/
theorem ae_brownian_right_dyadic_linear_drops {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ n ≥ N,
      W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω <
        -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
  let X : ℕ → Ω → ℝ := brownianDyadicBlockMeasurableVersion hW u
  let σ : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (X n) (borel ℝ)
  let E := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N,
      {ω | brownianDyadicBlockTailSum X n ω <
        -K * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)}
  have hprob : P E = 1 := by
    simpa [X, E] using ae_brownian_dyadic_measurableVersion_tailSum_drops hW u K hK
  have hbound : ∀ n, σ n ≤ (inferInstance : MeasurableSpace Ω) :=
    brownianDyadicBlockMeasurableVersions_le_ambient hW u
  have htail : MeasurableSet[limsup σ atTop] E := by
    simpa [X, E, σ] using measurableSet_brownianDyadicBlockTailSum_limsup (X := X) K
  have hEm : MeasurableSet E :=
    (limsup_le_iSup.trans (iSup_le hbound)) E htail
  have hE : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff]
    change P Eᶜ = 0
    have hfin : P E ≠ ∞ := by rw [hprob]; simp
    rw [measure_compl hEm hfin, measure_univ, hprob]
    simp
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
      brownianDyadicBlockTailSum X n ω =
        W (u + (1 / 2 : ℝ≥0) ^ n) ω - W u ω := by
    rw [ae_all_iff]
    exact fun n => ae_brownianDyadicBlockMeasurableVersionTailSum_eq_increment hW u n
  filter_upwards [hE, hall] with ω hω hωeq
  change ω ∈ E at hω
  simp only [E, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici] at hω
  intro N
  obtain ⟨n, hn, hdrop⟩ := hω N
  exact ⟨n, hn, by simpa only [Set.mem_ofPred_eq, hωeq n] using hdrop⟩

/-- A Brownian bridge almost surely takes values below its time-zero value arbitrarily close to
time zero from the right. This excludes the cyclic seam from being a local minimum before the
Vervaat rotation. -/
theorem ae_brownianBridge_has_right_drop_at_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∃ t : Set.Icc (0 : ℝ) 1, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧
        W ⟨(t : ℝ), t.2.1⟩ ω - (t : ℝ) * W 1 ω < W 0 ω := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      W ((1 / 2 : ℝ≥0) ^ n) ω - W 0 ω <
        -((k : ℝ) + 1) * ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) := by
    rw [ae_all_iff]
    intro k
    simpa using ae_brownian_right_dyadic_linear_drops hW (0 : ℝ≥0)
      ((k : ℝ) + 1) (by positivity)
  filter_upwards [hall] with ω hω
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (|W 1 ω|)
  have hscale : ∀ᶠ n : ℕ in atTop,
      ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) < min ε 1 := by
    have hpow := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (1 / 2 : ℝ≥0) < 1))
    have hcoe : Tendsto (fun n : ℕ => ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)))
        atTop (𝓝 0) := NNReal.tendsto_coe.2 hpow
    exact hcoe.eventually (eventually_lt_nhds (lt_min hε zero_lt_one))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hscale
  obtain ⟨n, hn, hdrop⟩ := hω k N
  let h : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n
  have hhpos : 0 < (h : ℝ) := by positivity
  have hhsmall : (h : ℝ) < min ε 1 := hN n hn
  let t : Set.Icc (0 : ℝ) 1 := ⟨(h : ℝ), ⟨le_of_lt hhpos, (lt_min_iff.mp hhsmall).2.le⟩⟩
  refine ⟨t, hhpos, (lt_min_iff.mp hhsmall).1, ?_⟩
  have hk' : |W 1 ω| < (k : ℝ) := by exact_mod_cast hk
  have hcoeff : 0 < (k : ℝ) + 1 + W 1 ω := by
    have hbound : -|W 1 ω| ≤ W 1 ω := neg_abs_le (W 1 ω)
    linarith
  have hneg : (h : ℝ) * ((k : ℝ) + 1 + W 1 ω) > 0 := mul_pos hhpos hcoeff
  dsimp [t]
  change W h ω - (h : ℝ) * W 1 ω < W 0 ω
  have hdrop' : W h ω - W 0 ω < -((k : ℝ) + 1) * (h : ℝ) := by
    simpa [h] using hdrop
  linarith

/-- The time-zero seam of a Brownian bridge is almost surely not a local minimum. -/
theorem ae_brownianBridge_zero_not_localMin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ¬ IsLocalMin (fun t : Set.Icc (0 : ℝ) 1 =>
      LISPowerLaw.bridgePath W hcont ω t) 0 := by
  filter_upwards [ae_brownianBridge_has_right_drop_at_zero hW] with ω hdrop
  intro hlocal
  change ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 0,
    LISPowerLaw.bridgePath W hcont ω 0 ≤ LISPowerLaw.bridgePath W hcont ω t at hlocal
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  obtain ⟨t, ht₀, htr, hvalue⟩ := hdrop r hr
  have htball : t ∈ Metric.ball (0 : Set.Icc (0 : ℝ) 1) r := by
    apply Metric.mem_ball.mpr
    have hdist : dist t (0 : Set.Icc (0 : ℝ) 1) = dist (t : ℝ) 0 := rfl
    rw [hdist]
    simpa [Real.dist_eq, abs_of_pos ht₀] using htr
  have hle := hball htball
  have hvalue' : LISPowerLaw.bridgePath W hcont ω t <
      LISPowerLaw.bridgePath W hcont ω 0 := by
    have htime : (t : ℝ).toNNReal = ⟨(t : ℝ), t.2.1⟩ := by
      exact Real.toNNReal_of_nonneg t.2.1
    simpa [LISPowerLaw.bridgePath, htime] using hvalue
  exact (not_le_of_gt hvalue') hle

/-- At a fixed interior time, Brownian bridge increments fall below zero arbitrarily close on the
right. The linear bridge drift is absorbed by choosing a larger integer barrier. -/
theorem ae_brownianBridge_has_right_drop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : Set.Icc (0 : ℝ) 1)
    (hu₀ : 0 < (u : ℝ)) (hu₁ : (u : ℝ) < 1) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∃ t : Set.Icc (0 : ℝ) 1, u < t ∧ (t : ℝ) < (u : ℝ) + ε ∧
        W ⟨(t : ℝ), t.2.1⟩ ω - (t : ℝ) * W 1 ω <
          W ⟨(u : ℝ), u.2.1⟩ ω - (u : ℝ) * W 1 ω := by
  let uN : ℝ≥0 := ⟨(u : ℝ), u.2.1⟩
  have hallK : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      W (uN + (1 / 2 : ℝ≥0) ^ n) ω - W uN ω <
        -((k : ℝ) + 1) * (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
    rw [ae_all_iff]
    intro k
    exact ae_brownian_right_dyadic_linear_drops hW uN ((k : ℝ) + 1) (by positivity)
  filter_upwards [hallK] with ω hω
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (|W 1 ω|)
  have hscale : ∀ᶠ n : ℕ in atTop,
      (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < min ε (1 - (u : ℝ)) := by
    have hpow := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (1 / 2 : ℝ≥0) < 1))
    have hcoe : Tendsto (fun n : ℕ => (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
      NNReal.tendsto_coe.2 hpow
    exact hcoe.eventually (eventually_lt_nhds (lt_min hε (sub_pos.mpr hu₁)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hscale
  obtain ⟨n, hn, hdrop⟩ := hω k N
  have hsmall := hN n hn
  let t : Set.Icc (0 : ℝ) 1 := ⟨((uN + (1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ), by
    constructor
    · have : 0 ≤ (u : ℝ) := u.2.1
      positivity
    · have hsum : (u : ℝ) + (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < 1 := by
        have := (lt_min_iff.mp hsmall).2
        exact by linarith
      exact_mod_cast hsum.le⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · have hstep : 0 < (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by positivity
    exact_mod_cast (lt_add_of_pos_right (u : ℝ) hstep)
  · have hstep := (lt_min_iff.mp hsmall).1
    change (u : ℝ) + (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < (u : ℝ) + ε
    linarith
  · have hstep : 0 < (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by positivity
    have hdrift : 0 < ((k : ℝ) + 1) + W 1 ω := by
      have hkuniv : |W 1 ω| < (k : ℝ) := by exact_mod_cast hk
      have hWlower : -|W 1 ω| ≤ W 1 ω := neg_abs_le (W 1 ω)
      linarith
    have hbridge :
        W (uN + (1 / 2 : ℝ≥0) ^ n) ω - W uN ω -
          (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * W 1 ω < 0 := by
      have hdrop' := hdrop
      have hKrw : (uN + (1 / 2 : ℝ≥0) ^ n : ℝ≥0) =
          uN + (1 / 2 : ℝ≥0) ^ n := rfl
      have hproduct : 0 < (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) *
          (((k : ℝ) + 1) + W 1 ω) := mul_pos hstep hdrift
      linarith
    have hrew₁ : (t : ℝ) = (u : ℝ) + (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
      rfl
    have hrew₂ : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) = uN + (1 / 2 : ℝ≥0) ^ n := by
      apply NNReal.eq
      exact_mod_cast hrew₁
    rw [hrew₂]
    have hcal : (t : ℝ) * W 1 ω - (u : ℝ) * W 1 ω =
        (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * W 1 ω := by rw [hrew₁]; ring
    linarith

def brownianTimeReverseAt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (u t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ u then W u ω - W (u - t) ω else W t ω - W 0 ω

theorem isGaussianProcess_brownianTimeReverseAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) :
    IsGaussianProcess (fun t ω => brownianTimeReverseAt W u t ω) P := by
  apply hW.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  intro t
  by_cases _ht : t ≤ u
  · let s : Finset ℝ≥0 := {u, u - t}
    refine ⟨s,
      { toFun := fun x => x ⟨u, by simp [s]⟩ - x ⟨u - t, by simp [s]⟩
        map_add' := by intro x y; simp; abel
        map_smul' := by intro c x; simp; ring }, ?_⟩
    intro ω
    simp [brownianTimeReverseAt, _ht, s]
  · let s : Finset ℝ≥0 := {t, 0}
    refine ⟨s,
      { toFun := fun x => x ⟨t, by simp [s]⟩ - x ⟨0, by simp [s]⟩
        map_add' := by intro x y; simp; abel
        map_smul' := by intro c x; simp; ring }, ?_⟩
    intro ω
    simp [brownianTimeReverseAt, _ht, s]

theorem isPreBrownianReal_brownianTimeReverseAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) :
    IsPreBrownianReal (fun t ω => brownianTimeReverseAt W u t ω) P := by
  let hB := hW.toIsPreBrownianReal
  have hG := isGaussianProcess_brownianTimeReverseAt hW u
  refine hG.isPreBrownianReal_of_covariance ?_ ?_
  · intro t
    by_cases ht : t ≤ u
    · simp only [brownianTimeReverseAt, ite_eq_left ht]
      rw [integral_sub, hB.integral_eval, hB.integral_eval, sub_zero]
      all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).integrable
    · simp only [brownianTimeReverseAt, ite_eq_right ht]
      rw [integral_sub, hB.integral_eval, hB.integral_eval, sub_zero]
      all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).integrable
  · intro s t hst
    have hprob := hB.isGaussianProcess.isProbabilityMeasure
    have hmem (r : ℝ≥0) : MemLp (W r) 2 P :=
      hB.isGaussianProcess.hasGaussianLaw_eval r |>.memLp_two
    by_cases htu : t ≤ u
    · have hsu : s ≤ u := hst.trans htu
      have hright : u - t ≤ u - s := tsub_le_tsub_left hst u
      simp only [brownianTimeReverseAt, ite_eq_left hsu, ite_eq_left htu]
      change cov[(W u) - W (u - s), (W u) - W (u - t); P] = _
      rw [covariance_sub_sub (hmem u) (hmem (u - s)) (hmem u) (hmem (u - t)),
        hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
      simp only [min_self, min_eq_right (tsub_le_self : u - t ≤ u),
        min_eq_left (tsub_le_self : u - s ≤ u), min_eq_right hright]
      rw [NNReal.coe_sub htu, NNReal.coe_sub hsu]
      ring
    · by_cases hsu : s ≤ u
      · have hut : u ≤ t := le_of_not_ge htu
        simp only [brownianTimeReverseAt, ite_eq_left hsu, ite_eq_right htu]
        change cov[(W u) - W (u - s), (W t) - W 0; P] = _
        rw [covariance_sub_sub (hmem u) (hmem (u - s)) (hmem t) (hmem 0),
          hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
        simp only [min_eq_left hut,
          min_eq_right (show (0 : ℝ≥0) ≤ u by positivity),
          min_eq_left (le_trans (tsub_le_self : u - s ≤ u) hut),
          min_eq_right (show (0 : ℝ≥0) ≤ u - s by positivity)]
        rw [NNReal.coe_sub hsu]
        ring
      · have hus : u ≤ s := le_of_not_ge hsu
        have hut : u ≤ t := hus.trans hst
        simp only [brownianTimeReverseAt, ite_eq_right hsu, ite_eq_right htu]
        change cov[(W s) - W 0, (W t) - W 0; P] = _
        rw [covariance_sub_sub (hmem s) (hmem 0) (hmem t) (hmem 0),
          hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
        simp only [min_eq_left hst,
          min_eq_right (show (0 : ℝ≥0) ≤ s by positivity),
          min_eq_left (show (0 : ℝ≥0) ≤ t by positivity), min_self]
        simp

/-- Reversing a Brownian path at a fixed time and continuing it with fresh forward increments
again gives a Brownian motion. -/
theorem isBrownianReal_brownianTimeReverseAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (u : ℝ≥0) :
    IsBrownianReal (fun t ω => brownianTimeReverseAt W u t ω) P := by
  refine ⟨isPreBrownianReal_brownianTimeReverseAt hW u, ?_⟩
  filter_upwards [hW.cont] with ω hω
  have hleft : Continuous (fun t : ℝ≥0 => W u ω - W (u - t) ω) := by
    exact continuous_const.sub (hω.comp (continuous_const.sub continuous_id))
  have hright : Continuous (fun t : ℝ≥0 => W t ω - W 0 ω) := by
    exact hω.sub continuous_const
  have hglue : ∀ t ∈ frontier {t : ℝ≥0 | t ≤ u},
      W u ω - W (u - t) ω = W t ω - W 0 ω := by
    intro t ht
    have ht' : t = u := by
      have hsub := frontier_Iic_subset u ht
      exact Set.mem_singleton_iff.mp hsub
    subst t
    simp
  exact hleft.if hglue hright

/-- At each fixed interior time, Brownian bridge increments fall below zero arbitrarily close on
the left. This follows by applying the right-side germ statement to the negated time reversal. -/
theorem ae_brownianBridge_has_left_drop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : Set.Icc (0 : ℝ) 1)
    (hu₀ : 0 < (u : ℝ)) (hu₁ : (u : ℝ) < 1) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∃ t : Set.Icc (0 : ℝ) 1, (t : ℝ) < (u : ℝ) ∧
        (u : ℝ) - ε < (t : ℝ) ∧
        W ⟨(t : ℝ), t.2.1⟩ ω - (t : ℝ) * W 1 ω <
          W ⟨(u : ℝ), u.2.1⟩ ω - (u : ℝ) * W 1 ω := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω => -brownianTimeReverseAt W (⟨(u : ℝ), u.2.1⟩) t ω
  have hV : IsBrownianReal V P :=
    (isBrownianReal_brownianTimeReverseAt hW ⟨(u : ℝ), u.2.1⟩).neg
  have hright : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      V ((1 / 2 : ℝ≥0) ^ n) ω - V 0 ω <
        -((k : ℝ) + 1) * ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) := by
    rw [ae_all_iff]
    intro k
    simpa using ae_brownian_right_dyadic_linear_drops hV (0 : ℝ≥0)
      ((k : ℝ) + 1) (by positivity)
  filter_upwards [hright] with ω hright
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (|W 1 ω|)
  have hscale : ∀ᶠ n : ℕ in atTop,
      ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) < min ε (u : ℝ) := by
    have hpow := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (1 / 2 : ℝ≥0) < 1))
    have hcoe : Tendsto (fun n : ℕ => ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)))
        atTop (𝓝 0) := NNReal.tendsto_coe.2 hpow
    exact hcoe.eventually (eventually_lt_nhds (lt_min hε hu₀))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hscale
  obtain ⟨n, hn, hdrop⟩ := hright k N
  let h : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n
  let uN : ℝ≥0 := ⟨(u : ℝ), u.2.1⟩
  have hhpos : 0 < (h : ℝ) := by positivity
  have hhsmall : (h : ℝ) < min ε (u : ℝ) := hN n hn
  have hhu : h ≤ uN := by
    exact_mod_cast (le_of_lt (lt_of_lt_of_le (lt_min_iff.mp hhsmall).2 (le_refl _)))
  have huNNpos : (0 : ℝ≥0) ≤ uN := by positivity
  have hbase : V 0 ω = 0 := by
    change -(if (0 : ℝ≥0) ≤ uN then W uN ω - W (uN - 0) ω else W 0 ω - W 0 ω) = 0
    by_cases hz : (0 : ℝ≥0) ≤ uN <;> simp [hz]
  have hdrop' : W (uN - h) ω - W uN ω < -((k : ℝ) + 1) * (h : ℝ) := by
    have htime : brownianTimeReverseAt W uN h ω = W uN ω - W (uN - h) ω := by
      simp [brownianTimeReverseAt, hhu]
    have hdrop₀ : V h ω - V 0 ω < -((k : ℝ) + 1) * (h : ℝ) := by
      simpa [h] using hdrop
    rw [hbase] at hdrop₀
    rw [show V h ω = -brownianTimeReverseAt W uN h ω from rfl] at hdrop₀
    rw [htime] at hdrop₀
    linarith
  let t : Set.Icc (0 : ℝ) 1 := ⟨(uN - h : ℝ≥0), by
    constructor
    · change 0 ≤ ((uN - h : ℝ≥0) : ℝ)
      exact (uN - h).val_nonneg
    · calc
        ((uN - h : ℝ≥0) : ℝ) ≤ (uN : ℝ) := by
          exact_mod_cast (tsub_le_self : uN - h ≤ uN)
        _ ≤ 1 := u.2.2⟩
  have htime : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) = uN - h := by
    apply NNReal.eq
    rfl
  have htval : (t : ℝ) = (u : ℝ) - (h : ℝ) := by
    change ((uN - h : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_sub hhu]
    rfl
  have htleft : (t : ℝ) < (u : ℝ) := by rw [htval]; linarith
  have htnear : (u : ℝ) - ε < (t : ℝ) := by
    rw [htval]
    linarith [(lt_min_iff.mp hhsmall).1]
  refine ⟨t, htleft, htnear, ?_⟩
  rw [htime]
  have hdrift : ((k : ℝ) + 1) - W 1 ω > 0 := by
    have habs : |W 1 ω| < (k : ℝ) := by exact_mod_cast hk
    linarith [le_abs_self (W 1 ω)]
  have hineq : W (uN - h) ω - W uN ω + (h : ℝ) * W 1 ω < 0 := by
    calc
      W (uN - h) ω - W uN ω + (h : ℝ) * W 1 ω <
          -((k : ℝ) + 1) * (h : ℝ) + (h : ℝ) * W 1 ω := by linarith [hdrop']
      _ = -((h : ℝ) * (((k : ℝ) + 1) - W 1 ω)) := by ring
      _ < 0 := by nlinarith [mul_pos hhpos hdrift]
  rw [htval]
  have huCast : (⟨(u : ℝ), u.2.1⟩ : ℝ≥0) = uN := rfl
  rw [huCast]
  rw [show (u : ℝ) = (uN : ℝ) from rfl]
  nlinarith [hineq]

/-- At each fixed interior time, a Brownian bridge is a regular point almost surely. -/
theorem ae_brownianBridge_isRegularPoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : Set.Icc (0 : ℝ) 1)
    (hu₀ : 0 < (u : ℝ)) (hu₁ : (u : ℝ) < 1) :
    ∀ᵐ ω ∂P, IsRegularPoint
      (fun t : Set.Icc (0 : ℝ) 1 => W ⟨(t : ℝ), t.2.1⟩ ω - (t : ℝ) * W 1 ω) u := by
  have hright := ae_brownianBridge_has_right_drop hW u hu₀ hu₁
  have hleft := ae_brownianBridge_has_left_drop hW u hu₀ hu₁
  filter_upwards [hright, hleft] with ω hright hleft
  intro ε hε
  constructor
  · obtain ⟨t, htt, hnear, hdrop⟩ := hleft ε hε
    exact ⟨t, by linarith, htt, hdrop⟩
  · obtain ⟨t, htt, hnear, hdrop⟩ := hright ε hε
    exact ⟨t, htt, by linarith, hdrop⟩

/-- Almost every Brownian bridge path has a null set of nonregular times. The proof combines
fixed-time regularity with Fubini, using the joint measurability of regularity for continuous paths. -/
theorem ae_brownianBridge_volume_not_isRegularPoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, volume {t : Set.Icc (0 : ℝ) 1 |
      ¬ IsRegularPoint (LISPowerLaw.bridgePath W hcont ω) t} = 0 := by
  let b : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω => LISPowerLaw.bridgePath W hcont ω
  have hb : AEMeasurable b P := aemeasurable_bridgePath hW hcont
  let bm : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := hb.mk b
  have hbm : Measurable bm := hb.measurable_mk
  have hbae : b =ᵐ[P] bm := hb.ae_eq_mk
  let good : Set (Set.Icc (0 : ℝ) 1 × Ω) := {q | IsRegularPoint (bm q.2) q.1}
  have hgood : MeasurableSet good := by
    change MeasurableSet {q : Set.Icc (0 : ℝ) 1 × Ω | IsRegularPoint (bm q.2) q.1}
    exact measurableSet_isRegularPoint_joint.preimage
      ((hbm.comp measurable_snd).prodMk measurable_fst)
  have hinterior : ∀ᵐ t : Set.Icc (0 : ℝ) 1 ∂(volume : Measure (Set.Icc (0 : ℝ) 1)),
      0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    rw [ae_iff]
    let bad : Set (Set.Icc (0 : ℝ) 1) := {t | ¬ (0 < (t : ℝ) ∧ (t : ℝ) < 1)}
    have hbad : bad ⊆ ({(0 : Set.Icc (0 : ℝ) 1), 1} : Set (Set.Icc (0 : ℝ) 1)) := by
      intro t ht
      simp only [bad, Set.mem_ofPred_eq, not_and_or] at ht
      rcases ht with ht | ht
      · left
        apply Subtype.ext
        exact le_antisymm (le_of_not_gt ht) t.2.1
      · right
        apply Subtype.ext
        exact le_antisymm t.2.2 (le_of_not_gt ht)
    change volume bad = 0
    apply le_antisymm
    · calc
        volume bad ≤ volume ({(0 : Set.Icc (0 : ℝ) 1), 1} : Set (Set.Icc (0 : ℝ) 1)) :=
          measure_mono hbad
        _ = 0 := by
          rw [show ({(0 : Set.Icc (0 : ℝ) 1), 1} : Set (Set.Icc (0 : ℝ) 1)) =
              {(0 : Set.Icc (0 : ℝ) 1)} ∪ {(1 : Set.Icc (0 : ℝ) 1)}
                by ext x; simp [or_comm]]
          have hzero : volume ({(0 : Set.Icc (0 : ℝ) 1)} : Set (Set.Icc (0 : ℝ) 1)) = 0 := by
            rw [unitInterval.volume_apply]
            simp
          have hone : volume ({(1 : Set.Icc (0 : ℝ) 1)} : Set (Set.Icc (0 : ℝ) 1)) = 0 := by
            rw [unitInterval.volume_apply]
            simp
          apply le_antisymm
          · calc
              volume ({(0 : Set.Icc (0 : ℝ) 1)} ∪ {(1 : Set.Icc (0 : ℝ) 1)}) ≤
                  volume {(0 : Set.Icc (0 : ℝ) 1)} + volume {(1 : Set.Icc (0 : ℝ) 1)} := by
                    exact measure_union_le (μ := (volume : Measure (Set.Icc (0 : ℝ) 1))) _ _
              _ = 0 := by rw [hzero, hone]; simp
          · exact bot_le
    · exact bot_le
  have hfixed : ∀ᵐ t : Set.Icc (0 : ℝ) 1 ∂(volume : Measure (Set.Icc (0 : ℝ) 1)), ∀ᵐ ω ∂P,
      IsRegularPoint (bm ω) t := by
    filter_upwards [hinterior] with t ht
    filter_upwards [ae_brownianBridge_isRegularPoint hW t ht.1 ht.2, hbae] with ω hω hbmω
    have hfun :
        (fun s : Set.Icc (0 : ℝ) 1 => W (s : ℝ).toNNReal ω - (s : ℝ) * W 1 ω) =
          (fun s : Set.Icc (0 : ℝ) 1 => W ⟨(s : ℝ), s.2.1⟩ ω - (s : ℝ) * W 1 ω) := by
      funext s
      congr 1
      exact congrArg (fun x : ℝ≥0 => W x ω) (Real.toNNReal_of_nonneg s.2.1)
    have hbω : b ω = (fun s : Set.Icc (0 : ℝ) 1 =>
        W (s : ℝ).toNNReal ω - (s : ℝ) * W 1 ω) := by
      funext s
      dsimp [b, LISPowerLaw.bridgePath]
    have hcoe : (b ω : Set.Icc (0 : ℝ) 1 → ℝ) = bm ω :=
      congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => (f : Set.Icc (0 : ℝ) 1 → ℝ)) hbmω
    have hbω' : (bm ω : Set.Icc (0 : ℝ) 1 → ℝ) =
        (fun s : Set.Icc (0 : ℝ) 1 => W (s : ℝ).toNNReal ω - (s : ℝ) * W 1 ω) :=
      hcoe.symm.trans hbω
    change IsRegularPoint (bm ω) t
    rw [hbω']
    exact hfun ▸ hω
  have hpaths : ∀ᵐ ω ∂P, ∀ᵐ t : Set.Icc (0 : ℝ) 1 ∂(volume : Measure (Set.Icc (0 : ℝ) 1)),
      IsRegularPoint (bm ω) t := (Measure.ae_ae_comm hgood).1 hfixed
  filter_upwards [hpaths, hbae] with ω hω hbmω
  rw [ae_iff] at hω
  have heq : LISPowerLaw.bridgePath W hcont ω = bm ω := by
    simpa [b] using hbmω
  rw [heq]
  exact hω

/-- A cyclic rotation of the unit interval preserves null sets under inverse image. The proof
splits at the wrap point and reduces each piece to translation invariance of Lebesgue measure. -/
theorem volume_rotate_preimage_eq_zero {B : Set (Set.Icc (0 : ℝ) 1)}
    (hBmeas : MeasurableSet B) (hB : volume B = 0)
    (τ : Set.Icc (0 : ℝ) 1) :
    volume {t : Set.Icc (0 : ℝ) 1 |
      Set.projIcc 0 1 zero_le_one (Int.fract ((τ : ℝ) + (t : ℝ))) ∈ B} = 0 := by
  let B' : Set ℝ := (↑) '' B
  have hB'meas : MeasurableSet B' :=
    unitInterval.measurableEmbedding_subtypeVal.measurableSet_image' hBmeas
  have hB' : volume B' = 0 := by
    simpa only [B', unitInterval.volume_apply] using hB
  have htranslate (c : ℝ) : volume ((fun x : ℝ => c + x) ⁻¹' B') = 0 := by
    have hp : MeasurePreserving (fun x : ℝ => c + x) volume volume :=
      measurePreserving_add_left volume c
    calc
      volume ((fun x : ℝ => c + x) ⁻¹' B') = Measure.map (fun x : ℝ => c + x) volume B' := by
        symm
        exact Measure.map_apply (by fun_prop) hB'meas
      _ = volume B' := by rw [hp.map_eq]
      _ = 0 := hB'
  let S : Set (Set.Icc (0 : ℝ) 1) := {t |
    Set.projIcc 0 1 zero_le_one (Int.fract ((τ : ℝ) + (t : ℝ))) ∈ B}
  let S₁ : Set (Set.Icc (0 : ℝ) 1) := {t | (τ : ℝ) + (t : ℝ) ∈ B'}
  let S₂ : Set (Set.Icc (0 : ℝ) 1) := {t | (τ : ℝ) - 1 + (t : ℝ) ∈ B'}
  let S₃ : Set (Set.Icc (0 : ℝ) 1) := {1}
  have hS : S ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    intro t ht
    dsimp [S] at ht
    have hτt0 : 0 ≤ (τ : ℝ) + (t : ℝ) := add_nonneg τ.2.1 t.2.1
    have hτt2 : (τ : ℝ) + (t : ℝ) ≤ 2 := by nlinarith [τ.2.2, t.2.2]
    have hrot :
        ((Set.projIcc 0 1 zero_le_one
          (Int.fract ((τ : ℝ) + (t : ℝ))) : Set.Icc (0 : ℝ) 1) : ℝ) =
          Int.fract ((τ : ℝ) + (t : ℝ)) := by
      exact congrArg Subtype.val (Set.projIcc_of_mem _
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    have hmem : Int.fract ((τ : ℝ) + (t : ℝ)) ∈ B' := by
      have hmem' : (Set.projIcc 0 1 zero_le_one
          (Int.fract ((τ : ℝ) + (t : ℝ))) : Set.Icc (0 : ℝ) 1) ∈ B := ht
      rw [← hrot]
      exact Set.mem_image_of_mem Subtype.val hmem'
    by_cases hlt : (τ : ℝ) + (t : ℝ) < 1
    · left
      left
      change (τ : ℝ) + (t : ℝ) ∈ B'
      rwa [Int.fract_eq_self.mpr ⟨hτt0, hlt⟩] at hmem
    ·
      by_cases htop : (τ : ℝ) + (t : ℝ) = 2
      · right
        have hτeq : (τ : ℝ) = 1 := by linarith [τ.2.2, t.2.2, htop]
        have htvalR : (t : ℝ) = 1 := by
          calc
            (t : ℝ) = ((τ : ℝ) + (t : ℝ)) - (τ : ℝ) := by ring
            _ = 2 - 1 := by rw [htop, hτeq]
            _ = 1 := by norm_num
        have htval : t = (1 : Set.Icc (0 : ℝ) 1) := Subtype.ext htvalR
        exact Set.mem_singleton_iff.mpr htval
      · left
        right
        have hsub0 : 0 ≤ (τ : ℝ) + (t : ℝ) - 1 := by
          linarith [le_of_not_gt hlt]
        have hsumlt : (τ : ℝ) + (t : ℝ) < 2 := lt_of_le_of_ne hτt2 htop
        have hsub1 : (τ : ℝ) + (t : ℝ) - 1 < 1 := by linarith
        have hfract : Int.fract ((τ : ℝ) + (t : ℝ)) =
            (τ : ℝ) + (t : ℝ) - 1 := by
          rw [← Int.fract_sub_one]
          exact Int.fract_eq_self.mpr ⟨hsub0, hsub1⟩
        change (τ : ℝ) - 1 + (t : ℝ) ∈ B'
        rw [hfract] at hmem
        convert hmem using 1
        ring
  have hSreal : ((fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) '' S) ⊆
      ((fun x : ℝ => (τ : ℝ) + x) ⁻¹' B') ∪
        ((fun x : ℝ => (τ : ℝ) - 1 + x) ⁻¹' B') ∪ ({1} : Set ℝ) := by
    rintro x ⟨t, ht, hxt⟩
    subst x
    rcases hS ht with h12 | h3
    · rcases h12 with h1 | h2
      · change (τ : ℝ) + (t : ℝ) ∈ B' at h1
        simp only [Set.mem_union]
        tauto
      · change (τ : ℝ) - 1 + (t : ℝ) ∈ B' at h2
        simp only [Set.mem_union]
        tauto
    · simp only [S₃, Set.mem_singleton_iff] at h3
      right
      simp [h3]
  have hS₁real : ((fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) '' S₁) ⊆
      (fun x : ℝ => (τ : ℝ) + x) ⁻¹' B' := by
    rintro x ⟨t, ht, hxt⟩
    subst x
    exact ht
  have hS₂real : ((fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) '' S₂) ⊆
      (fun x : ℝ => (τ : ℝ) - 1 + x) ⁻¹' B' := by
    rintro x ⟨t, ht, hxt⟩
    subst x
    exact ht
  have hS₁ : volume S₁ = 0 := by
    rw [unitInterval.volume_apply]
    apply le_antisymm
    · exact le_trans (measure_mono hS₁real) (le_of_eq (htranslate τ))
    · exact bot_le
  have hS₂ : volume S₂ = 0 := by
    rw [unitInterval.volume_apply]
    apply le_antisymm
    · exact le_trans (measure_mono hS₂real) (le_of_eq (htranslate ((τ : ℝ) - 1)))
    · exact bot_le
  have hS₃ : volume S₃ = 0 := by simp [S₃]
  have hSnull : volume ((S₁ ∪ S₂) ∪ S₃) = 0 := by
    apply le_antisymm
    · calc
        volume ((S₁ ∪ S₂) ∪ S₃) ≤ volume (S₁ ∪ S₂) + volume S₃ := by
          exact measure_union_le (μ := (volume : Measure (Set.Icc (0 : ℝ) 1))) _ _
        _ ≤ (volume S₁ + volume S₂) + volume S₃ := by
          exact add_le_add_left
            (measure_union_le (μ := (volume : Measure (Set.Icc (0 : ℝ) 1))) _ _) _
        _ = 0 := by rw [hS₁, hS₂, hS₃]; simp
    · exact bot_le
  have hsubset : S ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    intro t ht
    rcases hS ht with h12 | h3
    · exact Or.inl h12
    · exact Or.inr h3
  apply le_antisymm
  · calc
      volume S ≤ volume ((S₁ ∪ S₂) ∪ S₃) := measure_mono hsubset
      _ = 0 := hSnull
  · exact bot_le

/-- The representative in `[0,1]` of the cyclic translate of a unit-interval point. -/
def rotateUnitInterval (τ t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (Int.fract ((τ : ℝ) + (t : ℝ)))

theorem rotateUnitInterval_eq_of_add_lt {τ t : Set.Icc (0 : ℝ) 1}
    (hτt₀ : 0 ≤ (τ : ℝ) + (t : ℝ)) (hτt₁ : (τ : ℝ) + (t : ℝ) < 1) :
    (rotateUnitInterval τ t : ℝ) = (τ : ℝ) + (t : ℝ) := by
  unfold rotateUnitInterval
  rw [Int.fract_eq_self.mpr ⟨hτt₀, hτt₁⟩]
  exact congrArg Subtype.val (Set.projIcc_of_mem _ ⟨hτt₀, hτt₁.le⟩)

theorem rotateUnitInterval_eq_of_add_gt_one {τ t : Set.Icc (0 : ℝ) 1}
    (hτt₀ : 1 ≤ (τ : ℝ) + (t : ℝ)) (hτt₂ : (τ : ℝ) + (t : ℝ) < 2) :
    (rotateUnitInterval τ t : ℝ) = (τ : ℝ) + (t : ℝ) - 1 := by
  unfold rotateUnitInterval
  have hsub₀ : 0 ≤ (τ : ℝ) + (t : ℝ) - 1 := by linarith
  have hsub₁ : (τ : ℝ) + (t : ℝ) - 1 < 1 := by linarith
  rw [← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨hsub₀, hsub₁⟩]
  exact congrArg Subtype.val (Set.projIcc_of_mem _ ⟨hsub₀, hsub₁.le⟩)

/-- A cyclically shifted path, with a constant subtracted from all its values. -/
def cyclicShiftUnitInterval (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (τ t : Set.Icc (0 : ℝ) 1) : ℝ :=
  f (rotateUnitInterval τ t) - f τ

/-- Away from the wrap point, cyclic rotation and subtraction of a constant preserve regularity. -/
theorem isRegularPoint_cyclicShiftUnitInterval {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    {τ t : Set.Icc (0 : ℝ) 1} (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hseam : (τ : ℝ) + (t : ℝ) ≠ 1)
    (hreg : IsRegularPoint f (rotateUnitInterval τ t)) :
    IsRegularPoint (cyclicShiftUnitInterval f τ) t := by
  intro ε hε
  have hsum₀ : 0 ≤ (τ : ℝ) + (t : ℝ) := add_nonneg τ.2.1 t.2.1
  have hsum₂ : (τ : ℝ) + (t : ℝ) < 2 := by nlinarith [τ.2.2, ht₁]
  rcases lt_or_gt_of_ne hseam with hlt | hgt
  · have hrval : (rotateUnitInterval τ t : ℝ) = (τ : ℝ) + (t : ℝ) :=
      rotateUnitInterval_eq_of_add_lt hsum₀ hlt
    have hr₀ : 0 < (rotateUnitInterval τ t : ℝ) := by rw [hrval]; linarith [τ.2.1, ht₀]
    have hr₁ : (rotateUnitInterval τ t : ℝ) < 1 := by rw [hrval]; exact hlt
    let δ : ℝ := min ε (min (t : ℝ) (min (1 - (t : ℝ))
      (1 - (rotateUnitInterval τ t : ℝ))))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδε : δ ≤ ε := (min_le_left _ _).trans (le_refl _)
    have hδt : δ ≤ (t : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδ1t : δ ≤ 1 - (t : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ1r : δ ≤ 1 - (rotateUnitInterval τ t : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨⟨r₁, h₁lo, h₁hi, h₁drop⟩, ⟨r₂, h₂lo, h₂hi, h₂drop⟩⟩ := hreg δ hδ
    have h₁loR : (rotateUnitInterval τ t : ℝ) - δ < (r₁ : ℝ) := by exact_mod_cast h₁lo
    have h₁hiR : (r₁ : ℝ) < (rotateUnitInterval τ t : ℝ) := by exact_mod_cast h₁hi
    have h₂loR : (rotateUnitInterval τ t : ℝ) < (r₂ : ℝ) := by exact_mod_cast h₂lo
    have h₂hiR : (r₂ : ℝ) < (rotateUnitInterval τ t : ℝ) + δ := by exact_mod_cast h₂hi
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨(r₁ : ℝ) - (τ : ℝ), by
      constructor
      · have hpos : 0 < (r₁ : ℝ) - (τ : ℝ) := by
          rw [hrval] at h₁loR
          linarith [h₁loR, hδt, τ.2.1]
        linarith
      · rw [hrval] at h₁hiR
        have hlt' : (r₁ : ℝ) - (τ : ℝ) < (t : ℝ) := by linarith [h₁hiR]
        exact le_trans hlt'.le t.2.2⟩
    let t₂ : Set.Icc (0 : ℝ) 1 := ⟨(r₂ : ℝ) - (τ : ℝ), by
      constructor
      · have hpos : 0 < (r₂ : ℝ) - (τ : ℝ) := by
          rw [hrval] at h₂loR
          linarith [h₂loR, τ.2.1]
        linarith
      · rw [hrval] at h₂hiR
        have hlt' : (r₂ : ℝ) - (τ : ℝ) < 1 := by linarith [h₂hiR, hδ1r, τ.2.1]
        exact hlt'.le⟩
    have hrot₁ : rotateUnitInterval τ t₁ = r₁ := by
      apply Subtype.ext
      have hsum : (τ : ℝ) + (t₁ : ℝ) = (r₁ : ℝ) := by
        dsimp [t₁]
        ring
      rw [rotateUnitInterval_eq_of_add_lt]
      · exact hsum
      · rw [hsum]
        exact r₁.2.1
      · rw [hsum]
        rw [hrval] at h₁hiR
        linarith [h₁hiR, hlt]
    have hrot₂ : rotateUnitInterval τ t₂ = r₂ := by
      apply Subtype.ext
      have hsum : (τ : ℝ) + (t₂ : ℝ) = (r₂ : ℝ) := by
        dsimp [t₂]
        ring
      rw [rotateUnitInterval_eq_of_add_lt]
      · exact hsum
      · rw [hsum]
        exact r₂.2.1
      · rw [hsum]
        rw [hrval] at h₂hiR
        linarith [h₂hiR, hlt]
    refine ⟨⟨t₁, ?_, ?_, ?_⟩, ⟨t₂, ?_, ?_, ?_⟩⟩
    · rw [hrval] at h₁loR
      change (t : ℝ) - ε < (t₁ : ℝ)
      dsimp [t₁]
      linarith [h₁loR, hδε]
    · rw [hrval] at h₁hiR
      change (t₁ : ℝ) < (t : ℝ)
      dsimp [t₁]
      linarith [h₁hiR]
    · change f (rotateUnitInterval τ t₁) - f τ <
        f (rotateUnitInterval τ t) - f τ
      rw [hrot₁]
      exact sub_lt_sub_right h₁drop (f τ)
    · rw [hrval] at h₂loR
      change (t : ℝ) < (t₂ : ℝ)
      dsimp [t₂]
      linarith [h₂loR]
    · rw [hrval] at h₂hiR
      change (t₂ : ℝ) < (t : ℝ) + ε
      dsimp [t₂]
      linarith [h₂hiR, hδε]
    · change f (rotateUnitInterval τ t₂) - f τ <
        f (rotateUnitInterval τ t) - f τ
      rw [hrot₂]
      exact sub_lt_sub_right h₂drop (f τ)
  · have hgt' : 1 < (τ : ℝ) + (t : ℝ) := hgt
    have hrval : (rotateUnitInterval τ t : ℝ) = (τ : ℝ) + (t : ℝ) - 1 :=
      rotateUnitInterval_eq_of_add_gt_one hgt'.le hsum₂
    have hr₀ : 0 < (rotateUnitInterval τ t : ℝ) := by rw [hrval]; linarith
    have hr₁ : (rotateUnitInterval τ t : ℝ) < 1 := by rw [hrval]; linarith
    let δ : ℝ := min ε (min (1 - (t : ℝ))
      (min (rotateUnitInterval τ t : ℝ) (1 - (rotateUnitInterval τ t : ℝ))))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδε : δ ≤ ε := (min_le_left _ _).trans (le_refl _)
    have hδ1t : δ ≤ 1 - (t : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδr : δ ≤ (rotateUnitInterval τ t : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ1r : δ ≤ 1 - (rotateUnitInterval τ t : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨⟨r₁, h₁lo, h₁hi, h₁drop⟩, ⟨r₂, h₂lo, h₂hi, h₂drop⟩⟩ := hreg δ hδ
    have h₁loR : (rotateUnitInterval τ t : ℝ) - δ < (r₁ : ℝ) := by exact_mod_cast h₁lo
    have h₁hiR : (r₁ : ℝ) < (rotateUnitInterval τ t : ℝ) := by exact_mod_cast h₁hi
    have h₂loR : (rotateUnitInterval τ t : ℝ) < (r₂ : ℝ) := by exact_mod_cast h₂lo
    have h₂hiR : (r₂ : ℝ) < (rotateUnitInterval τ t : ℝ) + δ := by exact_mod_cast h₂hi
    let t₁ : Set.Icc (0 : ℝ) 1 := ⟨(r₁ : ℝ) + 1 - (τ : ℝ), by
      constructor
      · have hpos : 0 < (r₁ : ℝ) + 1 - (τ : ℝ) := by
          rw [hrval] at h₁loR
          linarith [h₁loR, hδr, τ.2.2]
        linarith
      · rw [hrval] at h₁hiR
        have hlt' : (r₁ : ℝ) + 1 - (τ : ℝ) < (t : ℝ) := by linarith [h₁hiR]
        exact le_trans hlt'.le t.2.2⟩
    let t₂ : Set.Icc (0 : ℝ) 1 := ⟨(r₂ : ℝ) + 1 - (τ : ℝ), by
      constructor
      · have hpos : 0 < (r₂ : ℝ) + 1 - (τ : ℝ) := by
          rw [hrval] at h₂loR
          linarith [h₂loR, τ.2.2]
        linarith
      · rw [hrval] at h₂hiR
        have hlt' : (r₂ : ℝ) + 1 - (τ : ℝ) < 1 := by
          linarith [h₂hiR, hδ1t]
        exact hlt'.le⟩
    have hrot₁ : rotateUnitInterval τ t₁ = r₁ := by
      apply Subtype.ext
      have hsum : (τ : ℝ) + (t₁ : ℝ) = (r₁ : ℝ) + 1 := by
        dsimp [t₁]
        ring
      rw [rotateUnitInterval_eq_of_add_gt_one]
      · rw [hsum]
        ring
      · rw [hsum]
        linarith [r₁.2.1]
      · rw [hsum]
        linarith [r₁.2.2]
    have hrot₂ : rotateUnitInterval τ t₂ = r₂ := by
      apply Subtype.ext
      have hsum : (τ : ℝ) + (t₂ : ℝ) = (r₂ : ℝ) + 1 := by
        dsimp [t₂]
        ring
      rw [rotateUnitInterval_eq_of_add_gt_one]
      · rw [hsum]
        ring
      · rw [hsum]
        linarith [r₂.2.1]
      · rw [hsum]
        linarith [r₂.2.2]
    refine ⟨⟨t₁, ?_, ?_, ?_⟩, ⟨t₂, ?_, ?_, ?_⟩⟩
    · rw [hrval] at h₁loR
      change (t : ℝ) - ε < (t₁ : ℝ)
      dsimp [t₁]
      linarith [h₁loR, hδε]
    · rw [hrval] at h₁hiR
      change (t₁ : ℝ) < (t : ℝ)
      dsimp [t₁]
      linarith [h₁hiR]
    · change f (rotateUnitInterval τ t₁) - f τ <
        f (rotateUnitInterval τ t) - f τ
      rw [hrot₁]
      exact sub_lt_sub_right h₁drop (f τ)
    · rw [hrval] at h₂loR
      change (t : ℝ) < (t₂ : ℝ)
      dsimp [t₂]
      linarith [h₂loR]
    · rw [hrval] at h₂hiR
      change (t₂ : ℝ) < (t : ℝ) + ε
      dsimp [t₂]
      linarith [h₂hiR, hδε]
    · change f (rotateUnitInterval τ t₂) - f τ <
        f (rotateUnitInterval τ t) - f τ
      rw [hrot₂]
      exact sub_lt_sub_right h₂drop (f τ)

/-- If a continuous path has a null nonregular set, the same holds after its Vervaat rotation,
provided the endpoints agree. The only omitted times are the rotation seam and the two endpoints. -/
theorem volume_vervaat_not_isRegularPoint_eq_zero_of_volume
    (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hbad : volume {s : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint f s} = 0) :
    volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (LISPowerLaw.vervaat f) t} = 0 := by
  let τ : Set.Icc (0 : ℝ) 1 := LISPowerLaw.firstArgmin f
  let seam : Set.Icc (0 : ℝ) 1 := ⟨1 - (τ : ℝ), by
    constructor <;> linarith [τ.2.1, τ.2.2]⟩
  let B : Set (Set.Icc (0 : ℝ) 1) := {s | ¬ IsRegularPoint f s}
  have hBmeas : MeasurableSet B := (LISPowerLaw.measurableSet_isRegularPoint f).compl
  have hrotate : volume {t : Set.Icc (0 : ℝ) 1 | rotateUnitInterval τ t ∈ B} = 0 :=
    volume_rotate_preimage_eq_zero hBmeas (by simpa [B] using hbad) τ
  let E : Set (Set.Icc (0 : ℝ) 1) := ({0} ∪ {1}) ∪ {seam}
  have hE : volume E = 0 := by
    change volume (({(0 : Set.Icc (0 : ℝ) 1)} ∪ {(1 : Set.Icc (0 : ℝ) 1)}) ∪ {seam}) = 0
    apply le_antisymm
    · calc
        volume (({(0 : Set.Icc (0 : ℝ) 1)} ∪ {(1 : Set.Icc (0 : ℝ) 1)}) ∪ {seam}) ≤
            volume ({(0 : Set.Icc (0 : ℝ) 1)} ∪ {(1 : Set.Icc (0 : ℝ) 1)}) + volume {seam} :=
          measure_union_le (μ := (volume : Measure (Set.Icc (0 : ℝ) 1))) _ _
        _ ≤ (volume {(0 : Set.Icc (0 : ℝ) 1)} + volume {(1 : Set.Icc (0 : ℝ) 1)}) +
              volume {seam} := by
          have hpair : volume ({(0 : Set.Icc (0 : ℝ) 1)} ∪ {(1 : Set.Icc (0 : ℝ) 1)}) ≤
              volume {(0 : Set.Icc (0 : ℝ) 1)} + volume {(1 : Set.Icc (0 : ℝ) 1)} := by
            exact measure_union_le (μ := (volume : Measure (Set.Icc (0 : ℝ) 1))) _ _
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_right hpair (volume {seam})
        _ = 0 := by simp
    · exact bot_le
  have hsubset : {t : Set.Icc (0 : ℝ) 1 |
      ¬ IsRegularPoint (LISPowerLaw.vervaat f) t} ⊆
        {t | rotateUnitInterval τ t ∈ B} ∪ E := by
    intro t ht
    by_contra hnot
    have hnotRot : rotateUnitInterval τ t ∉ B := by
      intro h
      exact hnot (Or.inl h)
    have hnotE : t ∉ E := by
      intro h
      exact hnot (Or.inr h)
    have ht₀ : 0 < (t : ℝ) := by
      by_contra h
      have hzero : t = (0 : Set.Icc (0 : ℝ) 1) :=
        Subtype.ext (le_antisymm (le_of_not_gt h) t.2.1)
      exact hnotE (by simp [E, hzero])
    have ht₁ : (t : ℝ) < 1 := by
      by_contra h
      have hone : t = (1 : Set.Icc (0 : ℝ) 1) :=
        Subtype.ext (le_antisymm t.2.2 (le_of_not_gt h))
      exact hnotE (by simp [E, hone])
    have hseam : (τ : ℝ) + (t : ℝ) ≠ 1 := by
      intro hs
      have hcut : t = seam := Subtype.ext (by dsimp [seam]; linarith)
      exact hnotE (by simp [E, hcut])
    have hregular : IsRegularPoint f (rotateUnitInterval τ t) := by
      simpa [B] using hnotRot
    have hshift := isRegularPoint_cyclicShiftUnitInterval ht₀ ht₁ hseam hregular
    have heq : cyclicShiftUnitInterval f τ = LISPowerLaw.vervaat f := by
      funext s
      dsimp [cyclicShiftUnitInterval, rotateUnitInterval, τ, LISPowerLaw.vervaat]
    have hshiftV : IsRegularPoint (LISPowerLaw.vervaat f) t := by
      simpa only [heq] using hshift
    exact ht hshiftV
  apply le_antisymm
  · calc
      volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (LISPowerLaw.vervaat f) t} ≤
          volume ({t | rotateUnitInterval τ t ∈ B} ∪ E) := measure_mono hsubset
      _ ≤ volume {t | rotateUnitInterval τ t ∈ B} + volume E :=
        measure_union_le (μ := (volume : Measure (Set.Icc (0 : ℝ) 1))) _ _
      _ = 0 := by rw [hrotate, hE]; simp
  · exact bot_le

/-- Almost every Vervaat transform of a Brownian bridge has a null set of nonregular times. -/
theorem ae_vervaat_brownianBridge_volume_not_isRegularPoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (LISPowerLaw.vervaat
      (LISPowerLaw.bridgePath W hcont ω)) t} = 0 := by
  filter_upwards [ae_brownianBridge_volume_not_isRegularPoint hW hcont,
    ae_bridgePath_endpoints_eq hW hcont] with ω hbad _hend
  exact volume_vervaat_not_isRegularPoint_eq_zero_of_volume
    (LISPowerLaw.bridgePath W hcont ω) hbad

/-- A null event transfers between processes with equal laws on a measurable path event. -/
theorem ae_not_mem_of_map_eq_of_measure_zero {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → E} {Y : Ω' → E} {A : Set E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P')
    (hlaw : P.map X = P'.map Y) (hA : MeasurableSet A)
    (hzero : P' {ω' | Y ω' ∈ A} = 0) : ∀ᵐ ω ∂P, X ω ∉ A := by
  rw [ae_iff]
  simp only [not_not]
  change P (X ⁻¹' A) = 0
  calc
    P (X ⁻¹' A) = (P.map X) A :=
      (Measure.map_apply_of_aemeasurable hX hA).symm
    _ = (P'.map Y) A := by rw [hlaw]
    _ = P' (Y ⁻¹' A) := Measure.map_apply_of_aemeasurable hY hA
    _ = 0 := hzero

/-- The Lebesgue-null nonregular-time property transfers from the Vervaat Brownian bridge law to
any process satisfying the defining law identity for a Brownian excursion. -/
theorem ae_volume_not_isRegularPoint {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)} {P : Measure Ω}
    (he_meas : ∀ t : Set.Icc (0 : ℝ) 1, Measurable fun ω => e ω t)
    (h : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (e ω) t} = 0 := by
  rcases h with ⟨Ω', mΩ', P', W, hcont, hP, hP', hW, he_raw, hv_raw, hlaw⟩
  let V : Ω' → Set.Icc (0 : ℝ) 1 → ℝ := fun ω =>
    LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω)
  have hV : AEMeasurable V P' := hv_raw
  have hVcont : ∀ᵐ ω ∂P', Continuous (V ω) := by
    simpa [V] using ae_continuous_vervaat_bridge hW hcont
  obtain ⟨v, hv, hvEq⟩ := exists_measurable_continuous_path_version hV hVcont
  have hVbad : ∀ᵐ ω ∂P', volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (V ω) t} = 0 := by
    simpa [V] using @ae_vervaat_brownianBridge_volume_not_isRegularPoint
      Ω' mΩ' P' hP' W hW hcont
  have hVgood : ∀ᵐ ω ∂P', volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (v ω) t} = 0 := by
    filter_upwards [hVbad, hvEq] with ω hbad heq
    simpa only [heq] using hbad
  have heC : Measurable e := measurable_continuous_sample he_meas
  have hrawlaw : P.map (fun ω => (e ω : Set.Icc (0 : ℝ) 1 → ℝ)) =
      P'.map (fun ω => (v ω : Set.Icc (0 : ℝ) 1 → ℝ)) := by
    calc
      P.map (fun ω => (e ω : Set.Icc (0 : ℝ) 1 → ℝ)) = P'.map V := hlaw
      _ = P'.map (fun ω => (v ω : Set.Icc (0 : ℝ) 1 → ℝ)) :=
        Measure.map_congr (Filter.EventuallyEq.symm hvEq)
  have heqLaw := @map_eq_of_raw_path_map_eq Ω Ω' inferInstance mΩ' P P' hP hP'
    e v heC.aemeasurable hv.aemeasurable hrawlaw
  let A : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {f | volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint f t} ≠ 0}
  have hA : MeasurableSet A := by
    simpa [A, Set.compl_ofPred] using measurableSet_volume_not_isRegularPoint.compl
  have hzero : P' {ω | v ω ∈ A} = 0 := by
    change P' {ω | volume {t : Set.Icc (0 : ℝ) 1 | ¬ IsRegularPoint (v ω) t} ≠ 0} = 0
    rw [← ae_iff]
    filter_upwards [hVgood] with ω hω
    simpa [A] using hω
  have htrans := ae_not_mem_of_map_eq_of_measure_zero heC.aemeasurable hv.aemeasurable
    heqLaw hA hzero
  filter_upwards [htrans] with ω hω
  simpa [A] using hω
end

end LISPowerLaw.Proofs.Regularity

end
