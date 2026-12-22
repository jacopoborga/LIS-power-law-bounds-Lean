module

public import LISPowerLaw.Proofs.BridgeLaw.UniformGridApproximation
public import LISPowerLaw.Proofs.BridgeLaw.BrownianMaxProduct
public import LISPowerLaw.Proofs.BridgeLaw.BridgeSupMeasurability

/-! Transfer finite-grid Brownian reflection bounds to continuous paths. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

/-- Brownian motion, centered at its initial value, as a continuous path on `[0,1]`. -/
noncomputable def centeredBrownianPath {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun t => W t ω) (ω : Ω) :
    C(I, ℝ) :=
  ⟨fun t => W t.1.toNNReal ω - W 0 ω,
    (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal) |>.sub continuous_const⟩

/-- The continuous Brownian maximum event with a terminal upper cutoff is bounded by the
reflected Gaussian tail. -/
theorem measure_brownian_continuous_max_lower_le_gaussian_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (x y ε : ℝ) (hε : 0 < ε) :
    P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
      W 1 ω - W 0 ω ≤ y} ≤ gaussianReal 0 1 (Set.Ici (2 * (x - ε) - y)) := by
  let A : ℕ → Set Ω := fun n =>
    {ω | (∃ k : Fin (n + 2), x - ε ≤
        W (uniformUnitGrid n k) ω - W (uniformUnitGrid n 0) ω) ∧
      W (uniformUnitGrid n (Fin.last (n + 1))) ω - W (uniformUnitGrid n 0) ω ≤ y}
  let E : ℕ → Set Ω := fun N => {ω | ∀ n, N ≤ n → ω ∈ A n}
  have hmono : Monotone E := by
    intro N M hNM ω hω n hn
    exact hω n (le_trans hNM hn)
  have htarget : {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
      W 1 ω - W 0 ω ≤ y} ⊆ ⋃ N, E N := by
    intro ω hω
    obtain ⟨N, hN⟩ := eventually_uniformUnitGrid_crosses_below_level
      (centeredBrownianPath W hcont ω) hω.1 hε
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    intro n hn
    obtain ⟨i, s, hs, hcross⟩ := hN n hn
    refine ⟨⟨i, ?_⟩, ?_⟩
    · have hgrid : s.1.toNNReal = uniformUnitGrid n i := by
        calc
          s.1.toNNReal = (uniformUnitGrid n i).val.toNNReal := congrArg Real.toNNReal hs
          _ = uniformUnitGrid n i := Real.toNNReal_of_nonneg (uniformUnitGrid n i).val_nonneg
      have hsample : (centeredBrownianPath W hcont ω) s =
          W (uniformUnitGrid n i) ω - W (uniformUnitGrid n 0) ω := by
        change W s.1.toNNReal ω - W 0 ω = _
        rw [hgrid, uniformUnitGrid_zero]
      linarith
    · simpa [uniformUnitGrid_zero, uniformUnitGrid_last] using hω.2
  have hbound : ∀ N, P (E N) ≤ gaussianReal 0 1 (Set.Ici (2 * (x - ε) - y)) := by
    intro N
    have hsub : E N ⊆ A N := by
      intro ω hω
      exact hω N le_rfl
    exact (measure_mono hsub).trans
      (measure_brownian_uniform_grid_max_lower_le_gaussian_tail hW N (x - ε) y)
  calc
    P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
        W 1 ω - W 0 ω ≤ y} ≤ P (⋃ N, E N) := measure_mono htarget
    _ = ⨆ N, P (E N) := hmono.measure_iUnion
    _ ≤ gaussianReal 0 1 (Set.Ici (2 * (x - ε) - y)) := iSup_le hbound


/-- Gaussian upper tails at thresholds approaching from below converge to the tail at their limit. -/
theorem gaussianReal_Ici_sub_inv_eq_iInf (a : ℝ) :
    gaussianReal 0 1 (Set.Ici a) =
      ⨅ n : ℕ, gaussianReal 0 1 (Set.Ici (a - 1 / (n + 1 : ℝ))) := by
  let s : ℕ → Set ℝ := fun n => Set.Ici (a - 1 / (n + 1 : ℝ))
  have hanti : Antitone s := by
    intro n m hnm z hz
    change a - 1 / (n + 1 : ℝ) ≤ z
    change a - 1 / (m + 1 : ℝ) ≤ z at hz
    have hdiv : 1 / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hnm 1
    linarith
  have hinter : (⋂ n, s n) = Set.Ici a := by
    ext z
    simp only [Set.mem_iInter, s, Set.mem_Ici]
    constructor
    · intro hz
      have hlim : Tendsto (fun n : ℕ => a - 1 / (n + 1 : ℝ)) atTop (nhds a) := by
        convert tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1; norm_num
      exact le_of_tendsto' hlim hz
    · intro hz n
      have hdiv : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
      linarith
  rw [← hinter]
  exact hanti.measure_iInter (fun n => (measurableSet_Ici).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩

/-- The continuous Brownian maximum event is bounded by the reflected Gaussian terminal tail. -/
theorem measure_brownian_continuous_max_lower_le_gaussian_tail_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (x y : ℝ) :
    P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
      W 1 ω - W 0 ω ≤ y} ≤ gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
  let a : ℝ := 2 * x - y
  have hbound (n : ℕ) :
      P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
        W 1 ω - W 0 ω ≤ y} ≤ gaussianReal 0 1 (Set.Ici (a - 1 / (n + 1 : ℝ))) := by
    have hε : 0 < (1 : ℝ) / (2 * (n + 1)) := by positivity
    have h := measure_brownian_continuous_max_lower_le_gaussian_tail
      hW hcont x y (1 / (2 * (n + 1))) hε
    have heq : 2 * (x - 1 / (2 * (n + 1 : ℝ))) - y = a - 1 / (n + 1 : ℝ) := by
      dsimp [a]
      field_simp
      ring
    rw [heq] at h
    exact h
  calc
    P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
        W 1 ω - W 0 ω ≤ y} ≤
        ⨅ n : ℕ, gaussianReal 0 1 (Set.Ici (a - 1 / (n + 1 : ℝ))) := le_iInf hbound
    _ = gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
      simpa [a] using (gaussianReal_Ici_sub_inv_eq_iInf (2 * x - y)).symm


/-- The lower reflection estimate passes from uniform grids to a continuous Brownian maximum. -/
theorem gaussian_tail_le_measure_brownian_continuous_max_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (x y ε : ℝ)
    (hx : 0 ≤ x) (hy : y ≤ x) (hε : 0 < ε) :
    gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
      P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
        W 1 ω - W 0 ω ≤ y} := by
  let A : ℕ → Set Ω := fun n =>
    {ω | (∃ k : Fin (n + 2), x ≤
        W (uniformUnitGrid n k) ω - W (uniformUnitGrid n 0) ω) ∧
      W (uniformUnitGrid n (Fin.last (n + 1))) ω - W (uniformUnitGrid n 0) ω ≤ y}
  let B : Set Ω := {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
    W 1 ω - W 0 ω ≤ y}
  have hsub (n : ℕ) : A n ⊆ B := by
    intro ω hω
    rcases hω with ⟨⟨i, hi⟩, hend⟩
    let s : Set.Icc (0 : ℝ) 1 := ⟨(uniformUnitGrid n i).val,
      ⟨(uniformUnitGrid n i).val_nonneg,
        by
          have hmono := monotone_uniformUnitGrid n (Fin.le_last i)
          rw [uniformUnitGrid_last] at hmono
          exact_mod_cast hmono⟩⟩
    have hsample : (centeredBrownianPath W hcont ω) s =
        W (uniformUnitGrid n i) ω - W (uniformUnitGrid n 0) ω := by
      change W s.1.toNNReal ω - W 0 ω = _
      have hsgrid : s.1.toNNReal = uniformUnitGrid n i := by
        dsimp [s]
        exact Real.toNNReal_of_nonneg (uniformUnitGrid n i).val_nonneg
      rw [hsgrid, uniformUnitGrid_zero]
    refine ⟨?_, ?_⟩
    · have hlevel : x ≤ (centeredBrownianPath W hcont ω) s := by
        rw [hsample]
        exact hi
      exact hlevel.trans (le_pathMaximum (centeredBrownianPath W hcont ω) s)
    · simpa [uniformUnitGrid_zero, uniformUnitGrid_last] using hend
  have herror (n : ℕ) :
      gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
        P (A n) + (n + 1) • ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 /
            (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))))) := by
    simpa [A] using gaussian_tail_le_brownian_uniform_grid_max_lower_add_exp_error
      hW n x y ε hx hy hε.le
  have hlim := tendsto_uniform_partition_increment_error hε
  have hsum : Tendsto (fun n : ℕ => P B + (n + 1) • ENNReal.ofReal
      (2 * Real.exp (-ε ^ 2 /
        (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))))) atTop (nhds (P B)) := by
    simpa using tendsto_const_nhds.add hlim
  have hfinal : gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤ P B := by
    apply ge_of_tendsto' hsum
    intro n
    let err := (n + 1) • ENNReal.ofReal
      (2 * Real.exp (-ε ^ 2 / (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))))
    calc
      gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤ P (A n) + err := by
        simpa [err] using herror n
      _ = err + P (A n) := add_comm _ _
      _ ≤ err + P B := add_le_add_right (measure_mono (hsub n)) err
      _ = P B + err := add_comm _ _
  simpa [B] using hfinal

/-- Gaussian tails with thresholds approaching from above increase to the tail at their limit. -/
theorem gaussianReal_Ici_add_inv_eq_iSup (a : ℝ) :
    gaussianReal 0 1 (Set.Ici a) =
      ⨆ n : ℕ, gaussianReal 0 1 (Set.Ici (a + 1 / (n + 1 : ℝ))) := by
  let s : ℕ → Set ℝ := fun n => Set.Ici (a + 1 / (n + 1 : ℝ))
  have hmono : Monotone s := by
    intro n m hnm z hz
    change a + 1 / (n + 1 : ℝ) ≤ z at hz
    change a + 1 / (m + 1 : ℝ) ≤ z
    have hdiv : 1 / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hnm 1
    linarith
  have hunion : (⋃ n, s n) = Set.Ioi a := by
    ext z
    simp only [Set.mem_iUnion, s, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · intro haz
      have hrecip := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hev : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < z - a :=
        hrecip.eventually (gt_mem_nhds (sub_pos.mpr haz))
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, by linarith⟩
  calc
    gaussianReal 0 1 (Set.Ici a) = gaussianReal 0 1 (Set.Ioi a) :=
      (gaussianReal_Ioi_eq_Ici a).symm
    _ = gaussianReal 0 1 (⋃ n, s n) := by rw [hunion]
    _ = ⨆ n, gaussianReal 0 1 (s n) := hmono.measure_iUnion

/-- The full continuous Brownian reflection identity, for nonnegative levels and a terminal
cutoff below the level. -/
theorem measure_brownian_continuous_max_reflection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ x) :
    P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
      W 1 ω - W 0 ω ≤ y} = gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
  apply le_antisymm
  · exact measure_brownian_continuous_max_lower_le_gaussian_tail_limit hW hcont x y
  · let a : ℝ := 2 * x - y
    have hbound (n : ℕ) :
        gaussianReal 0 1 (Set.Ici (a + 1 / (n + 1 : ℝ))) ≤
          P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
            W 1 ω - W 0 ω ≤ y} := by
      have hε : 0 < (1 : ℝ) / (2 * (n + 1)) := by positivity
      have h := gaussian_tail_le_measure_brownian_continuous_max_lower
        hW hcont x y (1 / (2 * (n + 1))) hx hy hε
      have heq : 2 * x + 2 * (1 / (2 * (n + 1 : ℝ))) - y =
          a + 1 / (n + 1 : ℝ) := by
        dsimp [a]
        field_simp
        ring
      rw [heq] at h
      exact h
    calc
      gaussianReal 0 1 (Set.Ici (2 * x - y)) =
          ⨆ n : ℕ, gaussianReal 0 1
            (Set.Ici (a + 1 / (n + 1 : ℝ))) := by
              simpa [a] using gaussianReal_Ici_add_inv_eq_iSup (2 * x - y)
      _ ≤ P {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
          W 1 ω - W 0 ω ≤ y} := iSup_le hbound


/-- The reflection identity transfers to the independent bridge and terminal Gaussian product. -/
theorem measure_bridge_terminal_product_max_eq_gaussian_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ x) :
    ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1))
      {p | x ≤ pathMaximum (p.1 + p.2 •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ≤ y} =
      gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
  rw [← measure_brownian_max_terminal_eq_product hW hcont x y]
  let S : Set Ω := {ω | x ≤ pathMaximum (brownianUnitPath W hcont ω) ∧ W 1 ω ≤ y}
  let T : Set Ω := {ω | x ≤ pathMaximum (centeredBrownianPath W hcont ω) ∧
    W 1 ω - W 0 ω ≤ y}
  have hST : S =ᵐ[P] T := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hzero
    have hpath : brownianUnitPath W hcont ω = centeredBrownianPath W hcont ω := by
      ext t
      simp [brownianUnitPath, centeredBrownianPath, hzero]
    change ω ∈ S ↔ ω ∈ T
    simp [S, T, hpath, hzero]
  rw [measure_congr hST]
  exact measure_brownian_continuous_max_reflection hW hcont hx hy


/-- The maximum of a path plus linear drift is monotone in the drift parameter. -/
theorem pathMaximum_add_linear_mono (b : C(I, ℝ)) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    pathMaximum (b + z₁ • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ≤
      pathMaximum (b + z₂ • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) := by
  let f₁ := b + z₁ • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))
  let f₂ := b + z₂ • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))
  have hpoint (t : I) : f₁ t ≤ f₂ t := by
    have ht : 0 ≤ (t : ℝ) := t.property.1
    dsimp [f₁, f₂]
    change b t + z₁ * (t : ℝ) ≤ b t + z₂ * (t : ℝ)
    have hmul := mul_le_mul_of_nonneg_right hz ht
    linarith
  calc
    pathMaximum f₁ = f₁ (pathMaximumPoint f₁) := rfl
    _ ≤ f₂ (pathMaximumPoint f₁) := hpoint _
    _ ≤ pathMaximum f₂ := le_pathMaximum f₂ _

/-- The bridge maximum slice probability is monotone in the terminal drift. -/
theorem measure_bridge_max_slice_mono {μ : Measure C(I, ℝ)} (x : ℝ)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    μ {b | x ≤ pathMaximum (b + z₁ •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} ≤
      μ {b | x ≤ pathMaximum (b + z₂ •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} := by
  apply measure_mono
  intro b hb
  exact hb.trans (pathMaximum_add_linear_mono b hz)
/-- The bridge maximum slice probability is the infimum of its values at drifts decreasing to a
fixed drift from above. -/
theorem measure_bridge_max_slice_right_limit {μ : Measure C(I, ℝ)} [IsFiniteMeasure μ]
    (x z : ℝ) :
    μ {b | x ≤ pathMaximum (b + z •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} =
      ⨅ n : ℕ, μ {b | x ≤ pathMaximum
        (b + (z + 1 / (n + 1 : ℝ)) •
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} := by
  let s : ℕ → Set (C(I, ℝ)) := fun n =>
    {b | x ≤ pathMaximum (b + (z + 1 / (n + 1 : ℝ)) •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))}
  have hanti : Antitone s := by
    intro n m hnm b hb
    change x ≤ pathMaximum (b + (z + 1 / (m + 1 : ℝ)) •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) at hb
    have hdiv : 1 / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hnm 1
    have hmono := pathMaximum_add_linear_mono b (show z + 1 / (m + 1 : ℝ) ≤
      z + 1 / (n + 1 : ℝ) by linarith)
    exact hb.trans hmono
  have hinter : (⋂ n, s n) =
      {b | x ≤ pathMaximum (b + z •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} := by
    ext b
    simp only [Set.mem_iInter, s]
    constructor
    · intro hb
      change x ≤ pathMaximum (b + z •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)) )
      have harg : Tendsto
          (fun n : ℕ => z + 1 / (n + 1 : ℝ)) atTop (nhds z) := by
        convert tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1; norm_num
      have hmax : Tendsto
          (fun n : ℕ => pathMaximum
            (b + (z + 1 / (n + 1 : ℝ)) •
              (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))) atTop
          (nhds (pathMaximum (b + z •
            (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))))) :=
        (continuous_pathMaximum_add_linear b).continuousAt.tendsto.comp harg
      apply ge_of_tendsto' hmax
      intro n
      exact hb n
    · intro hb n
      exact hb.trans (pathMaximum_add_linear_mono b
        (le_add_of_nonneg_right (by positivity)))
  rw [← hinter]
  apply hanti.measure_iInter
  · intro n
    change NullMeasurableSet {b | x ≤ pathMaximum
      (b + (z + 1 / (n + 1 : ℝ)) •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} μ
    exact (measurableSet_Ici.preimage
      (continuous_pathMaximum.comp (continuous_id.add continuous_const)).measurable).nullMeasurableSet
  · exact ⟨0, measure_ne_top _ _⟩


/-- Probability that a bridge path plus a linear terminal drift reaches `x`. -/
noncomputable def bridgeMaxSliceProbability (μ : Measure C(I, ℝ)) (x z : ℝ) : ENNReal :=
  μ {b | x ≤ pathMaximum (b + z •
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))}

/-- The bridge maximum slice probability is right-continuous in its drift. -/
theorem tendsto_bridgeMaxSliceProbability_right {μ : Measure C(I, ℝ)} [IsFiniteMeasure μ]
    (x z : ℝ) :
    Tendsto (bridgeMaxSliceProbability μ x) (nhdsWithin z (Set.Ioi z))
      (nhds (bridgeMaxSliceProbability μ x z)) := by
  have hmono : Monotone (bridgeMaxSliceProbability μ x) := by
    intro z₁ z₂ hz
    exact measure_bridge_max_slice_mono x hz
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact lt_of_lt_of_le hc (hmono hw.le)
  · intro c hc
    have hseq : bridgeMaxSliceProbability μ x z =
        ⨅ n : ℕ, bridgeMaxSliceProbability μ x
          (z + 1 / (n + 1 : ℝ)) := by
      simpa [bridgeMaxSliceProbability] using
        measure_bridge_max_slice_right_limit (μ := μ) x z
    have hlt : (⨅ n : ℕ, bridgeMaxSliceProbability μ x
        (z + 1 / (n + 1 : ℝ))) < c := by
      rw [← hseq]
      exact hc
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp hlt
    have hδ : 0 < (1 : ℝ) / (n + 1) := by positivity
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right z hδ))] with w hw hwupper
    exact (hmono hwupper.le).trans_lt (by simpa using hn)


/-- The Gaussian density integral over a shrinking interval ending at `a` has right derivative
`gaussianPDFReal 0 1 a` at zero. -/
theorem hasDerivAt_gaussianPDFReal_interval_integral (a : ℝ) :
    HasDerivAt (fun δ : ℝ => ∫ t in a - δ..a, gaussianPDFReal 0 1 t)
      (gaussianPDFReal 0 1 a) 0 := by
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  have hf : Continuous f := by
    dsimp [f]
    rw [gaussianPDFReal_def]
    fun_prop
  have hF : HasDerivAt (fun u : ℝ => ∫ t in u..a, f t) (-f a) a :=
    intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable a a)
      (hf.stronglyMeasurableAtFilter volume (nhds a)) hf.continuousAt
  have hsub : HasDerivAt (fun δ : ℝ => a - δ) (-1) 0 := by
    change HasDerivAt ((fun _ : ℝ => a) - id) (-1) 0
    simpa only [zero_sub] using
      (hasDerivAt_const (c := a) (x := 0)).sub (hasDerivAt_id 0)
  have hF' : HasDerivAt (fun u : ℝ => ∫ t in u..a, f t) (-f a) (a - 0) := by
    simpa using hF
  have h := hF'.comp 0 hsub
  simpa [Function.comp_def, f] using h


/-- The Gaussian mass of `(a - δ, a]`, viewed from `δ ≥ 0`, has right derivative equal to the
Gaussian density at `a`. -/
theorem hasDerivWithinAt_gaussianReal_Ioc (a : ℝ) :
    HasDerivWithinAt (fun δ : ℝ =>
      (gaussianReal 0 1 (Set.Ioc (a - δ) a)).toReal)
      (gaussianPDFReal 0 1 a) (Set.Ici 0) 0 := by
  have hderiv := (hasDerivAt_gaussianPDFReal_interval_integral a).hasDerivWithinAt (s := Set.Ici 0)
  apply hderiv.congr
  · intro δ hδ
    have hle : a - δ ≤ a := sub_le_self _ hδ
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [← intervalIntegral.integral_of_le hle]
    rw [ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg_of_forall hle fun t => gaussianPDFReal_nonneg 0 1 t)]
  · simp


/-- On a positive terminal interval, the drifted bridge maximum event is bounded between the
zero-drift and right-endpoint drift rectangles. -/
theorem measure_bridge_max_slice_rectangle_bounds
    {μ : Measure C(I, ℝ)} {δ x : ℝ} :
    μ {b | x ≤ pathMaximum b} * gaussianReal 0 1 (Set.Ioc 0 δ) ≤
      (μ.prod (gaussianReal 0 1))
        {p | x ≤ pathMaximum (p.1 + p.2 •
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ∈ Set.Ioc 0 δ} ∧
    (μ.prod (gaussianReal 0 1))
        {p | x ≤ pathMaximum (p.1 + p.2 •
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ∈ Set.Ioc 0 δ} ≤
      μ {b | x ≤ pathMaximum (b + δ •
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} *
        gaussianReal 0 1 (Set.Ioc 0 δ) := by
  let J : Set ℝ := Set.Ioc 0 δ
  let A₀ : Set C(I, ℝ) := {b | x ≤ pathMaximum b}
  let Aδ : Set C(I, ℝ) := {b | x ≤ pathMaximum
    (b + δ • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))}
  let S : Set (C(I, ℝ) × ℝ) :=
    {p | x ≤ pathMaximum (p.1 + p.2 •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ∈ J}
  have hleft : A₀ ×ˢ J ⊆ S := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    change x ≤ pathMaximum b at hb
    have hmono := pathMaximum_add_linear_mono b (z₁ := 0) (z₂ := z) hz.1.le
    have hmono' : pathMaximum b ≤ pathMaximum
        (b + z • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) := by
      simpa using hmono
    exact ⟨hb.trans hmono', hz⟩
  have hright : S ⊆ Aδ ×ˢ J := by
    rintro ⟨b, z⟩ ⟨hs, hz⟩
    refine ⟨?_, hz⟩
    exact hs.trans (pathMaximum_add_linear_mono b (z₁ := z) (z₂ := δ) hz.2)
  have hA₀ : MeasurableSet A₀ :=
    measurableSet_Ici.preimage continuous_pathMaximum.measurable
  have hAδ : MeasurableSet Aδ := by
    exact measurableSet_Ici.preimage
      (continuous_pathMaximum.comp (continuous_id.add continuous_const)).measurable
  have hJ : MeasurableSet J := measurableSet_Ioc
  constructor
  · calc
      μ A₀ * gaussianReal 0 1 J = (μ.prod (gaussianReal 0 1)) (A₀ ×ˢ J) :=
        (Measure.prod_prod A₀ J).symm
      _ ≤ (μ.prod (gaussianReal 0 1)) S := measure_mono hleft
  · calc
      (μ.prod (gaussianReal 0 1)) S ≤
          (μ.prod (gaussianReal 0 1)) (Aδ ×ˢ J) := measure_mono hright
      _ = μ Aδ * gaussianReal 0 1 J := Measure.prod_prod Aδ J


/-- The reflection identity turns a positive terminal interval into the difference of two Gaussian
tails under the bridge-terminal product law. -/
theorem gaussian_tail_interval_eq_bridge_product_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x δ : ℝ}
    (hx : 0 ≤ x) (hδ : 0 < δ) (hδx : δ ≤ x) :
    gaussianReal 0 1 (Set.Ici (2 * x - δ)) =
      gaussianReal 0 1 (Set.Ici (2 * x)) +
        ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1))
          {p | x ≤ pathMaximum (p.1 + p.2 •
            (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧
            p.2 ∈ Set.Ioc 0 δ} := by
  let Eδ : Set (C(I, ℝ) × ℝ) :=
    {p | x ≤ pathMaximum (p.1 + p.2 •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ≤ δ}
  let E0 : Set (C(I, ℝ) × ℝ) :=
    {p | x ≤ pathMaximum (p.1 + p.2 •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ≤ 0}
  let J : Set (C(I, ℝ) × ℝ) :=
    {p | x ≤ pathMaximum (p.1 + p.2 •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ∈ Set.Ioc 0 δ}
  have hEδ : MeasurableSet Eδ := by
    have hmax : MeasurableSet {p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} :=
      measurableSet_Ici.preimage continuous_pathMaximum_add_linear_joint.measurable
    change MeasurableSet
      ({p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} ∩
       {p | p.2 ≤ δ})
    exact hmax.inter (measurableSet_Iic.preimage continuous_snd.measurable)
  have hE0 : MeasurableSet E0 := by
    have hmax : MeasurableSet {p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} :=
      measurableSet_Ici.preimage continuous_pathMaximum_add_linear_joint.measurable
    change MeasurableSet
      ({p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} ∩
       {p | p.2 ≤ 0})
    exact hmax.inter (measurableSet_Iic.preimage continuous_snd.measurable)
  have hJ : MeasurableSet J := by
    have hmax : MeasurableSet {p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} :=
      measurableSet_Ici.preimage continuous_pathMaximum_add_linear_joint.measurable
    change MeasurableSet
      ({p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} ∩
       {p | p.2 ∈ Set.Ioc 0 δ})
    exact hmax.inter (measurableSet_Ioc.preimage continuous_snd.measurable)
  have hdisj : Disjoint E0 J := by
    rw [Set.disjoint_left]
    rintro ⟨b, z⟩ ⟨_, hz0⟩ ⟨_, hz⟩
    exact (not_lt_of_ge hz0) hz.1
  have hunion : Eδ = E0 ∪ J := by
    ext ⟨b, z⟩
    simp only [Eδ, E0, J, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hm, hz⟩
      by_cases hz0 : z ≤ 0
      · exact Or.inl ⟨hm, hz0⟩
      · exact Or.inr ⟨hm, ⟨lt_of_not_ge hz0, hz⟩⟩
    · rintro (⟨hm, hz⟩ | ⟨hm, ⟨hzpos, hzδ⟩⟩)
      · exact ⟨hm, hz.trans (le_of_lt hδ)⟩
      · exact ⟨hm, hzδ⟩
  have hsum : ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) Eδ =
      ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) E0 +
        ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) J := by
    rw [hunion]
    exact measure_union hdisj hJ
  have hδprod : ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) Eδ =
      gaussianReal 0 1 (Set.Ici (2 * x - δ)) := by
    simpa [Eδ] using measure_bridge_terminal_product_max_eq_gaussian_tail
      hW hcont hx hδx
  have h0prod : ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) E0 =
      gaussianReal 0 1 (Set.Ici (2 * x)) := by
    simpa [E0] using measure_bridge_terminal_product_max_eq_gaussian_tail
      hW hcont hx (by linarith : 0 ≤ x)
  calc
    gaussianReal 0 1 (Set.Ici (2 * x - δ)) =
        ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) Eδ := hδprod.symm
    _ = ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) E0 +
        ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) J := hsum
    _ = gaussianReal 0 1 (Set.Ici (2 * x)) +
        ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1)) J := by rw [h0prod]


/-- The Gaussian tail increment is trapped between the zero-drift and endpoint-drift bridge
slices times the Gaussian terminal interval mass. -/
theorem gaussian_tail_increment_bridge_slice_sandwich
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hδx : δ ≤ x) :
    gaussianReal 0 1 (Set.Ici (2 * x)) +
        (P.map (bridgePath W hcont)) {b | x ≤ pathMaximum b} *
          gaussianReal 0 1 (Set.Ioc 0 δ) ≤
      gaussianReal 0 1 (Set.Ici (2 * x - δ)) ∧
    gaussianReal 0 1 (Set.Ici (2 * x - δ)) ≤
      gaussianReal 0 1 (Set.Ici (2 * x)) +
        (P.map (bridgePath W hcont))
          {b | x ≤ pathMaximum (b + δ •
            (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} *
          gaussianReal 0 1 (Set.Ioc 0 δ) := by
  have hrect := measure_bridge_max_slice_rectangle_bounds
    (μ := P.map (bridgePath W hcont)) (δ := δ) (x := x)
  have htail := gaussian_tail_interval_eq_bridge_product_event
    hW hcont (x := x) (δ := δ) hx.le hδ hδx
  constructor
  · calc
      gaussianReal 0 1 (Set.Ici (2 * x)) +
          (P.map (bridgePath W hcont)) {b | x ≤ pathMaximum b} *
            gaussianReal 0 1 (Set.Ioc 0 δ) ≤
          gaussianReal 0 1 (Set.Ici (2 * x)) +
            ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1))
              {p | x ≤ pathMaximum (p.1 + p.2 •
                (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)) ) ∧
                p.2 ∈ Set.Ioc 0 δ} := add_le_add_right hrect.1 _
      _ = gaussianReal 0 1 (Set.Ici (2 * x - δ)) := by rw [← htail]
  · calc
      gaussianReal 0 1 (Set.Ici (2 * x - δ)) = gaussianReal 0 1 (Set.Ici (2 * x)) +
          ((P.map (bridgePath W hcont)).prod (gaussianReal 0 1))
            {p | x ≤ pathMaximum (p.1 + p.2 •
              (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧
              p.2 ∈ Set.Ioc 0 δ} := htail
      _ ≤ gaussianReal 0 1 (Set.Ici (2 * x)) +
          (P.map (bridgePath W hcont))
            {b | x ≤ pathMaximum (b + δ •
              (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} *
              gaussianReal 0 1 (Set.Ioc 0 δ) := add_le_add_right hrect.2 _


/-- Shifting the threshold of a Gaussian upper tail to the left has right derivative equal to the
density at the original threshold. -/
theorem hasDerivWithinAt_gaussianReal_Ici_sub (a : ℝ) :
    HasDerivWithinAt (fun δ : ℝ =>
      (gaussianReal 0 1 (Set.Ici (a - δ))).toReal -
        (gaussianReal 0 1 (Set.Ici a)).toReal)
      (gaussianPDFReal 0 1 a) (Set.Ici 0) 0 := by
  have hmass := hasDerivWithinAt_gaussianReal_Ioc a
  apply hmass.congr
  · intro δ hδ
    have hδ0 : 0 ≤ δ := hδ
    have hunion : Set.Ioi (a - δ) = Set.Ioc (a - δ) a ∪ Set.Ioi a := by
      ext z
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hz
        by_cases hza : z ≤ a
        · exact Or.inl ⟨hz, hza⟩
        · exact Or.inr (lt_of_not_ge hza)
      · rintro (⟨hz, hza⟩ | hza)
        · exact hz
        · exact lt_of_le_of_lt (sub_le_self a hδ0) hza
    have hdisj : Disjoint (Set.Ioc (a - δ) a) (Set.Ioi a) := by
      rw [Set.disjoint_left]
      intro z hz hza
      exact (not_lt_of_ge hz.2) hza
    have hsplit : gaussianReal 0 1 (Set.Ici (a - δ)) =
        gaussianReal 0 1 (Set.Ici a) + gaussianReal 0 1 (Set.Ioc (a - δ) a) := by
      calc
        gaussianReal 0 1 (Set.Ici (a - δ)) = gaussianReal 0 1 (Set.Ioi (a - δ)) :=
          (gaussianReal_Ioi_eq_Ici (a - δ)).symm
        _ = gaussianReal 0 1 (Set.Ioc (a - δ) a ∪ Set.Ioi a) := by rw [hunion]
        _ = gaussianReal 0 1 (Set.Ioc (a - δ) a) + gaussianReal 0 1 (Set.Ioi a) :=
          measure_union hdisj measurableSet_Ioi
        _ = gaussianReal 0 1 (Set.Ioc (a - δ) a) + gaussianReal 0 1 (Set.Ici a) := by
          rw [gaussianReal_Ioi_eq_Ici]
        _ = gaussianReal 0 1 (Set.Ici a) + gaussianReal 0 1 (Set.Ioc (a - δ) a) := add_comm _ _
    have hsplitReal :
        (gaussianReal 0 1 (Set.Ici (a - δ))).toReal -
          (gaussianReal 0 1 (Set.Ici a)).toReal =
        (gaussianReal 0 1 (Set.Ioc (a - δ) a)).toReal := by
      rw [hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      ring
    simp [hsplitReal]
  · simp


/-- The Gaussian mass of `(0,δ]` has right derivative equal to its density at zero. -/
theorem hasDerivWithinAt_gaussianReal_Ioc_zero_right :
    HasDerivWithinAt (fun δ : ℝ => (gaussianReal 0 1 (Set.Ioc 0 δ)).toReal)
      (gaussianPDFReal 0 1 0) (Set.Ici 0) 0 := by
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  have hf : Continuous f := by
    dsimp [f]
    rw [gaussianPDFReal_def]
    fun_prop
  have hF : HasDerivAt (fun u : ℝ => ∫ t in 0..u, f t) (f 0) 0 := by
    simpa using intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 0) (hf.stronglyMeasurableAtFilter volume (nhds 0)) hf.continuousAt
  have hderiv := hF.hasDerivWithinAt (s := Set.Ici 0)
  apply hderiv.congr
  · intro δ hδ
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [← intervalIntegral.integral_of_le hδ]
    rw [ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg_of_forall hδ fun t => gaussianPDFReal_nonneg 0 1 t)]
  · simp


/-- The real-valued bridge maximum slice is right-continuous at every drift. -/
theorem tendsto_bridgeMaxSliceProbability_toReal_right
    {μ : Measure C(I, ℝ)} [IsFiniteMeasure μ] (x z : ℝ) :
    Tendsto (fun w => (bridgeMaxSliceProbability μ x w).toReal)
      (nhdsWithin z (Set.Ioi z))
      (nhds (bridgeMaxSliceProbability μ x z).toReal) := by
  have hfinite : bridgeMaxSliceProbability μ x z ≠ ⊤ := by
    exact measure_ne_top _ _
  exact (ENNReal.continuousAt_toReal hfinite).tendsto.comp
    (tendsto_bridgeMaxSliceProbability_right (μ := μ) x z)


/-- The bridge maximum probability is the ratio of the Gaussian density at `2x` to that at zero.
This is obtained by differentiating the reflection identity through the positive terminal
interval sandwich. -/
theorem bridge_maximum_probability_eq_density_ratio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x : ℝ} (hx : 0 < x) :
    ((P.map (bridgePath W hcont)) {b | x ≤ pathMaximum b}).toReal =
      gaussianPDFReal 0 1 (2 * x) / gaussianPDFReal 0 1 0 := by
  let μ : Measure C(I, ℝ) := P.map (bridgePath W hcont)
  let q : ℝ := (μ {b | x ≤ pathMaximum b}).toReal
  let F : ℝ → ℝ := fun δ =>
    (gaussianReal 0 1 (Set.Ici (2 * x - δ))).toReal -
      (gaussianReal 0 1 (Set.Ici (2 * x))).toReal
  let M : ℝ → ℝ := fun δ => (gaussianReal 0 1 (Set.Ioc 0 δ)).toReal
  let G : ℝ → ℝ := fun δ => (bridgeMaxSliceProbability μ x δ).toReal
  have hF : HasDerivWithinAt F (gaussianPDFReal 0 1 (2 * x)) (Set.Ici 0) 0 := by
    simpa [F] using hasDerivWithinAt_gaussianReal_Ici_sub (2 * x)
  have hM : HasDerivWithinAt M (gaussianPDFReal 0 1 0) (Set.Ici 0) 0 := by
    simpa [M] using hasDerivWithinAt_gaussianReal_Ioc_zero_right
  have hG : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds q) := by
    simpa [G, q, μ, bridgeMaxSliceProbability] using
      (tendsto_bridgeMaxSliceProbability_toReal_right (μ := μ) x 0)
  have hFsl : Tendsto (slope F 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianPDFReal 0 1 (2 * x))) := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    exact hF.mono (Set.Ioi_subset_Ici le_rfl)
  have hMsl : Tendsto (slope M 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianPDFReal 0 1 0)) := by
    apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    exact hM.mono (Set.Ioi_subset_Ici le_rfl)
  have hden : gaussianPDFReal 0 1 0 ≠ 0 :=
    (gaussianPDFReal_pos 0 1 0 (by norm_num)).ne'
  have hratio : Tendsto (fun δ => slope F 0 δ / slope M 0 δ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (gaussianPDFReal 0 1 (2 * x) / gaussianPDFReal 0 1 0)) := by
    exact hFsl.div hMsl hden
  have hMpos : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < M δ := by
    have hnear := hMsl.eventually (Ioi_mem_nhds (gaussianPDFReal_pos 0 1 0 (by norm_num)))
    filter_upwards [hnear, self_mem_nhdsWithin] with δ hδ hδpos
    have hδ0 : 0 < δ := hδpos
    have hslope : slope M 0 δ = M δ / δ := by
      simp only [slope, vsub_eq_sub, sub_zero]
      simp [M]
      rw [div_eq_mul_inv]
      ring
    rw [hslope] at hδ
    rcases (div_pos_iff).mp hδ with hpos | hneg
    · exact hpos.1
    · exact False.elim ((not_lt_of_ge (le_of_lt hδ0)) hneg.2)
  have hquot : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      F δ / M δ = slope F 0 δ / slope M 0 δ := by
    filter_upwards [self_mem_nhdsWithin, hMpos] with δ hδ hδM
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    have hFslope : slope F 0 δ = F δ / δ := by
      simp only [slope, vsub_eq_sub, sub_zero]
      simp [F]
      rw [div_eq_mul_inv]
      ring
    have hMslope : slope M 0 δ = M δ / δ := by
      simp only [slope, vsub_eq_sub, sub_zero]
      simp [M]
      rw [div_eq_mul_inv]
      ring
    rw [hFslope, hMslope]
    field_simp [hδ0, ne_of_gt hδM]
  have hqle : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), q ≤ F δ / M δ := by
    have hδx : Set.Iio x ∈ nhdsWithin 0 (Set.Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, hδx, hMpos] with δ hδ hδx hδM
    have hδ0 : 0 < δ := hδ
    have hsand := gaussian_tail_increment_bridge_slice_sandwich hW hcont
      (x := x) (δ := δ) hx hδ0 (le_of_lt hδx)
    have hleft := ENNReal.toReal_mono (measure_ne_top _ _) hsand.1
    rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul] at hleft
    have hleft' : q * M δ ≤ F δ := by
      simpa [q, M, F, μ, sub_eq_add_neg] using (by linarith :
        ((μ {b | x ≤ pathMaximum b}).toReal) *
          (gaussianReal 0 1 (Set.Ioc 0 δ)).toReal ≤
          (gaussianReal 0 1 (Set.Ici (2 * x - δ))).toReal -
            (gaussianReal 0 1 (Set.Ici (2 * x))).toReal)
    exact (le_div_iff₀ hδM).2 hleft'
  have hgle : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), F δ / M δ ≤ G δ := by
    have hδx : Set.Iio x ∈ nhdsWithin 0 (Set.Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, hδx, hMpos] with δ hδ hδx hδM
    have hδ0 : 0 < δ := hδ
    have hsand := gaussian_tail_increment_bridge_slice_sandwich hW hcont
      (x := x) (δ := δ) hx hδ0 (le_of_lt hδx)
    have hright := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩) hsand.2
    rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul] at hright
    have hright' : F δ ≤ G δ * M δ := by
      dsimp [F, G, M, q, μ, bridgeMaxSliceProbability]
      linarith
    exact (div_le_iff₀ hδM).2 hright'
  have heq : q = gaussianPDFReal 0 1 (2 * x) / gaussianPDFReal 0 1 0 := by
    have hconst : Tendsto (fun _ : ℝ => q) (nhdsWithin 0 (Set.Ioi 0)) (nhds q) :=
      tendsto_const_nhds
    have hlow : (fun _ : ℝ => q) ≤ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ => slope F 0 δ / slope M 0 δ) := by
      filter_upwards [hqle, hquot] with δ hqleδ hquotδ
      rw [← hquotδ]
      exact hqleδ
    have hupp : (fun δ => slope F 0 δ / slope M 0 δ) ≤ᶠ[nhdsWithin 0 (Set.Ioi 0)] G := by
      filter_upwards [hgle, hquot] with δ hgleδ hquotδ
      rw [← hquotδ]
      exact hgleδ
    exact le_antisymm
      (le_of_tendsto_of_tendsto hconst hratio hlow)
      (le_of_tendsto_of_tendsto hratio hG hupp)
  simp [q, μ, heq]


/-- The standard Gaussian density ratio at `2x` and zero is the bridge tail exponential. -/
theorem gaussianPDFReal_ratio_two_mul_eq_exp (x : ℝ) :
    gaussianPDFReal 0 1 (2 * x) / gaussianPDFReal 0 1 0 = Real.exp (-2 * x ^ 2) := by
  simp only [gaussianPDFReal_def, sub_zero]
  have hc : (Real.sqrt (2 * Real.pi * (1 : ℝ≥0))) ≠ 0 := by positivity
  field_simp [hc]
  norm_num


/-- The positive-level tail of the Brownian bridge maximum. -/
theorem bridge_sup_tail_positive
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x : ℝ} (hx : 0 < x) :
    P {ω | ∃ t : I, x ≤ bridgePath W hcont ω t} =
      ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
  have hbridge : AEMeasurable (bridgePath W hcont) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hset : MeasurableSet {b : C(I, ℝ) | x ≤ pathMaximum b} :=
    measurableSet_Ici.preimage continuous_pathMaximum.measurable
  calc
    P {ω | ∃ t : I, x ≤ bridgePath W hcont ω t} =
        (P.map (bridgePath W hcont)) {b | x ≤ pathMaximum b} := by
      rw [measure_bridgeSup_eq_measure_pathMaximum hcont x]
      exact (Measure.map_apply_of_aemeasurable hbridge hset).symm
    _ = ENNReal.ofReal (((P.map (bridgePath W hcont))
        {b | x ≤ pathMaximum b}).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
      rw [bridge_maximum_probability_eq_density_ratio hW hcont hx,
        gaussianPDFReal_ratio_two_mul_eq_exp]


/-- The Brownian bridge maximum has the standard reflection-principle tail. -/
theorem bridge_sup_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | ∃ t : I, x ≤ bridgePath W hcont ω t} =
      ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
  rcases lt_or_eq_of_le hx with hpos | hzero
  · exact bridge_sup_tail_positive hW hcont hpos
  · subst x
    exact bridge_sup_tail_at_zero hW hcont

end LISPowerLaw.Proofs.BridgeLaw

end
