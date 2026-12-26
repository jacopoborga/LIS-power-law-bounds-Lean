# Power-law bounds for Brownian separable permutons and cographons

This Lean 4 project formalizes every numbered result below from Borga, Da Silva and Gwynne, *Power-law bounds for increasing subsequences in Brownian separable permutons and homogeneous sets in Brownian cographons*. Each listed statement is a sealed, frozen anchor. The 191 frozen anchors (85 definitions and 106 theorems) are sealed; the library is `sorry`-free and the axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

The paper appeared in *Advances in Mathematics* **439** (2024), article **109480**. The reference version for this project is [arXiv:2303.17030v4](https://arxiv.org/abs/2303.17030v4) of 23 December 2026, which corrects a few minor mistakes. Section, result and equation numbers follow v4. We have not compared them with the journal version.

The formalization was written against the corrected TeX that the author supplied before v4 was posted. The two TeX files have the same section, result and equation numbers. The 22 numbered results have the same statements: 19 are identical in the source and three differ only by a removed color macro. Line numbers in the Lean comments and the source ranges in the manifest refer to the earlier file. In the v4 file, lines 1–230 keep their numbers and every later line number is 6 higher. For example, `L803–816` in the comments is lines 809–822 of v4 (Lemma 2.5).

| TeX file | SHA-256 |
|---|---|
| arXiv v4, `LIS-sep-perm_LHS-brw-cogr.tex` | `eb3278ecbe46c1e54cc0b8b1fddbc4f0178b6022c1e51af64b0caf5493fc243d` |
| Corrected TeX supplied before v4 | `d249168325c47a0444a475b145b99f9a739ca966a02b30784178a6d3fc155d77` |

The [paper-to-Lean correspondence](docs/CORRESPONDENCE.md) maps the 22 results and 58 groups of objects to their declarations and explains the conventions and exclusions. It records the author’s decisions to use the simple Markov property in Proposition 2.3 (Deviation 12) and to retain ζ ≥ 0 throughout Proposition 3.3 (Deviation 18).

The current release is **v1.2** (26 December 2026). It adds a short [statement file](#statement-file-for-palomar) for the three main results, with its proofs and metadata, to v1.1. No theorem statement or definition of the library has changed since v1.0.

## Formalized results

Every statement block below is copied verbatim from its frozen source declaration and ends at the signature's `:=`.

### Theorem 1.1 — `LISPowerLaw.thm_upper_lower_perm`

```lean
theorem thm_upper_lower_perm (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    (1 / 2 < alphaStar ⟨p, hp0, hp1⟩ ∧ alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩ ∧
      betaStar ⟨p, hp0, hp1⟩ < 1) ∧
    ∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ∧
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) :=
```

### Theorem 1.3 — `LISPowerLaw.thm_upper_lower_graphons`

```lean
theorem thm_upper_lower_graphons (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    (∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤
              ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) ∧
            ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) ≤
              (n : ℝ) ^ β)}) atTop (𝓝 0)) ∧
    (∀ α < alphaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
      ∀ β > betaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤
              ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ) ∧
            ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ) ≤
              (n : ℝ) ^ β)}) atTop (𝓝 0)) :=
```

### Corollary 1.4 — `LISPowerLaw.cor_upper_lower_graphons`

```lean
theorem cor_upper_lower_graphons (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    ∀ α < alphaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
    ∀ β > betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤
              (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ∧
            (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ≤
              (n : ℝ) ^ β)}) atTop (𝓝 0) :=
```

### Lemma 2.1(a) — `LISPowerLaw.Paper.lem2_1_a_local_minima`

```lean
theorem lem2_1_a_local_minima
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P,
      let L := {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (e ω) m}
      (∀ m ∈ L, ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u) ∧
        L.Countable ∧ Set.InjOn (e ω) L ∧ Dense L :=
```

### Lemma 2.1(b) — `LISPowerLaw.Paper.lem2_1_b_unequal_durations`

```lean
theorem lem2_1_b_unequal_durations
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, ∀ hm : m ∈ Set.Ioo (0 : I) 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → e ω m ≤ e ω x,
      volume (splitCell (e ω) m hm ∩ Set.Iio m) ≠
        volume (splitCell (e ω) m hm ∩ Set.Ioi m) :=
```

### Lemma 2.1(c) — `LISPowerLaw.Paper.lem2_1_c_unique_minimum`

```lean
theorem lem2_1_c_unique_minimum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ x y : I, IsRegularPoint (e ω) x → IsRegularPoint (e ω) y → x < y →
      ∃ m : I, IsUniqueMinOn (e ω) x y m ∧ ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u :=
```

### Lemma 2.1(d) — `LISPowerLaw.Paper.lem2_1_d_total_order`

```lean
theorem lem2_1_d_total_order (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P) :
    ∀ᵐ ω ∂P, IsStrictTotalOrder {t : I // IsRegularPoint (e ω) t}
      (fun x y => ExcPrec (e ω) (s ω) x y) :=
```

### Lemma 2.1(e) — `LISPowerLaw.Paper.lem2_1_e_hausdorff_dimension`

```lean
theorem lem2_1_e_hausdorff_dimension
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, dimH {t : I | ¬ IsRegularPoint (e ω) t} = 1 / 2 :=
```

### Lemma 2.2 (clique law) — `LISPowerLaw.Paper.lem2_2_clique_law`

```lean
theorem lem2_2_clique_law (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (M' : Ω' → ProbabilityMeasure (I × I))
    (Z' : ℕ → Ω' → I × I)
    (he'_meas : ∀ t : I, Measurable fun ω => e' ω t) (he' : IsBrownianExcursion e' P')
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P')
    (hes' : IndepFun (fun ω t => e' ω t) s' P')
    (hM'_meas : Measurable[_, borel _] M')
    (hM' : ∀ᵐ ω ∂P', (M' ω : Measure (I × I)) = sepPermuton (e' ω) (s' ω))
    (hZ'_meas : ∀ i, Measurable (Z' i)) (hZ' : IsCondIIDSample P' M' Z')
    (n : ℕ) :
    IdentDistrib
      (fun ω => (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum)
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)) P P' :=
```

### Lemma 2.2 (independent law) — `LISPowerLaw.Paper.lem2_2_independent_law`

```lean
theorem lem2_2_independent_law (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (M' : Ω' → ProbabilityMeasure (I × I))
    (Z' : ℕ → Ω' → I × I)
    (he'_meas : ∀ t : I, Measurable fun ω => e' ω t) (he' : IsBrownianExcursion e' P')
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus
      (⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩ : I)) P')
    (hes' : IndepFun (fun ω t => e' ω t) s' P')
    (hM'_meas : Measurable[_, borel _] M')
    (hM' : ∀ᵐ ω ∂P', (M' ω : Measure (I × I)) = sepPermuton (e' ω) (s' ω))
    (hZ'_meas : ∀ i, Measurable (Z' i)) (hZ' : IsCondIIDSample P' M' Z')
    (n : ℕ) :
    IdentDistrib
      (fun ω => (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum)
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)) P P' :=
```

### Proposition 2.3 (self-similar Markov) — `LISPowerLaw.Paper.prop2_3_self_similar_markov`

```lean
theorem prop2_3_self_similar_markov
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∃ Q : ℝ≥0 → Measure (ℝ≥0 → ℝ≥0),
      IsAbsorbedPositiveSelfSimilarMarkov Q (-(1 / 2 : ℝ)) ∧
      HasLaw (fun ω (h : ℝ≥0) => (taggedFragmentLength (e ω) (U ω) h).toNNReal) (Q 1) P :=
```

### Proposition 2.3 (Laplace exponent) — `LISPowerLaw.Paper.prop2_3_laplace_exponent`

```lean
theorem prop2_3_laplace_exponent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    (∀ᵐ ω ∂P, taggedLampertiXi (e ω) (U ω) 1 ≠ ⊤) ∧
    ∀ q : ℝ, -(1 / 2 : ℝ) < q →
      let ξ₁ := fun ω => (taggedLampertiXi (e ω) (U ω) 1).toReal
      Integrable (fun ω => Real.exp (-q * ξ₁ ω)) P ∧
      0 < (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) ∧
      Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))) levyMeasureTagged ∧
      -Real.log (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) =
        ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂levyMeasureTagged :=
```

### Lemma 2.5 — `LISPowerLaw.Paper.lem2_5_asymptotics`

```lean
theorem lem2_5_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
    (hnonarith : IsNonArithmeticLevyPair d ν) (hν : ν ≠ 0)
    (a aStar : ℝ) (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : (d : ℝ) * (-aStar) + (∫ x, 1 - Real.exp (aStar * (x : ℝ)) ∂ν) = -a)
    (hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (aStar * x)) ν) :
    let weight := fun (b x : ℝ) (ω : Ω) =>
      let S := firstPassageTime (fun u => η u ω) x
      Real.exp (-a * S.toReal - b * η S.toNNReal ω)
    (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧
      Asymptotics.IsEquivalent atTop (fun x => ∫ ω, weight b x ω ∂P)
        (fun x => c * Real.exp (-(aStar + b) * x))) ∧
    ∀ b : ℝ, -aStar < b → ∀ x : ℝ, 0 < x →
      Integrable (weight b x) P ∧
        (∫ ω, weight b x ω ∂P) ≤ Real.exp (-(aStar + b) * x) :=
```

### Proposition 3.1 — `LISPowerLaw.Paper.prop3_1_asymptotics`

```lean
theorem prop3_1_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P),
      let survival := fun ε : Set.Ioi (0 : ℝ) => P {ω |
        (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω)}
      (∀ ε, survival ε ≤ ENNReal.ofReal ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩)) ∧
      Asymptotics.IsEquivalent atBot (fun ε => (survival ε).toReal)
        (fun ε => c * (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) :=
```

### Proposition 3.3 — `LISPowerLaw.Paper.prop3_3_asymptotics`

```lean
theorem prop3_3_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P),
      let Y := fun (ε : Set.Ioi (0 : ℝ)) (ω : Ω) =>
        if (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω)
        then taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0
      (∀ ε, Integrable (Y ε) P) ∧
      Asymptotics.IsEquivalent atBot (fun ε => ∫ ω, Y ε ω ∂P)
        (fun ε => c * (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) ∧
      (-lambdaLower ⟨p, hp0, hp1⟩ < ζ → ∀ ε,
        (∫ ω, Y ε ω ∂P) ≤ (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) :=
```

### Proposition 3.4 — `LISPowerLaw.Paper.prop3_4_asymptotics`

```lean
theorem prop3_4_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hV : HasLaw V (volume : Measure I) P)
      (_hUV : IndepFun U V P)
      (_hUVind : IndepFun (fun ω => (U ω, V ω))
        (fun ω => ((fun t => e ω t), s ω)) P),
      Asymptotics.IsEquivalent atBot
        (fun ε : Set.Ioi (0 : ℝ) => (P {ω |
          (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ∧
          (taggedHittingTime (e ω) (V ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V ω)}).toReal)
        (fun ε => c * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) :=
```

### Proposition 4.1 — `LISPowerLaw.Paper.prop4_1_diverges_in_probability`

```lean
theorem prop4_1_diverges_in_probability (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ K : ℝ,
      Tendsto (fun n : ℕ => P {ω |
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ α ≤ K})
        atTop (𝓝 0) :=
```

### Lemma 4.2 — `LISPowerLaw.Paper.lem4_2_increasing_permutation`

```lean
theorem lem4_2_increasing_permutation (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P) :
    ∀ (n : ℕ) (hn : 0 < n),
      let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
      ∀ᵐ ω ∂P, ∀ Λ : Finset (Fin n),
        (∀ i ∈ Λ, (taggedHittingTime (e ω) (V i ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V i ω)) →
        (Λ : Set (Fin n)).Pairwise (fun i j =>
          Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
            (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε))) →
        (inducedPerm fun k : Fin Λ.card =>
          let t := V (Λ.orderEmbOfFin rfl k) ω
          (t, excPsi (e ω) (s ω) t)) = 1 :=
```

### Lemma 4.3 — `LISPowerLaw.Gates.W2.clm2_occupancy_bound`

```lean
theorem clm2_occupancy_bound (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ) (hn : 0 < n),
      P {ω | ∃ i : Fin n, (n : ℝ) ^ ζ ≤ (Set.ncard {j : Fin n | V j ω ∈ taggedCell (e ω) (V i ω)
          (taggedHittingTime (e ω) (V i ω)
            ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩)} : ℝ)} ≤
        ENNReal.ofReal (c₁ * (n : ℝ) * Real.exp (-c₂ * (n : ℝ) ^ ζ)) :=
```

### Lemma 4.4 — `LISPowerLaw.Gates.W2.clm3_H_finite`

```lean
theorem clm3_H_finite (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) :
    ∀ ε' : ℝ, 0 < ε' → ∃ δ : Set.Ioi (0 : ℝ),
      P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ = ⊤} ≤ ENNReal.ofReal ε' :=
```

### Lemma 4.5 — `LISPowerLaw.Paper.lem4_5_conditional`

```lean
theorem lem4_5_conditional (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) (fun ω i => V i ω) P) :
    ∀ δ : Set.Ioi (0 : ℝ),
      let A := {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤}
      0 < P A → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
        1 - c₁ * Real.exp (-c₂ * (n : ℝ)) ≤
          (ProbabilityTheory.cond P A {ω | (δ : ℝ) * (n : ℝ) / 3 ≤ min
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ)
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} :
              ℝ)}).toReal :=
```

### Proposition 5.1 — `LISPowerLaw.Paper.prop5_1_discarding_bound`

```lean
theorem prop5_1_discarding_bound (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1}) :
    ∀ ε : Set.Ioo (0 : ℝ) 1,
      P {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ≤
        ENNReal.ofReal (3 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) :=
```

### Lemma 5.2 — `LISPowerLaw.Paper.lem5_2_lambdaUpper_pos`

```lean
theorem lem5_2_lambdaUpper_pos (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < lambdaUpper ⟨p, hp0, hp1⟩ :=
```

### Lemma 5.3 — `LISPowerLaw.Gates.W3.sup_delta_beta_attained`

```lean
theorem sup_delta_beta_attained (p : Set.Ioo (0 : ℝ) 1) :
    ∃ β : Set.Ioo (0 : ℝ) (Real.log 2), ∃ δ : Set.Ioi (0 : ℝ),
      lambdaUpper p = min ((β : ℝ) * δ)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
          kappaStar p γ (expNeg β)) :=
```

### Proposition 5.4 — `LISPowerLaw.Gates.W3.prop_first_step2`

```lean
theorem prop_first_step2 (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1})
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (hm : 0 < m) :
    P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} ≤ ENNReal.ofReal ((r : ℝ) ^ m) :=
```

### Proposition 5.5 — `LISPowerLaw.Gates.W3.prop_second_step2`

```lean
theorem prop_second_step2 (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε} ≤
      ⨅ γ : Set.Iio (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(γ : ℝ) * m) * ε ^ kappaStar ⟨p, hp0, hp1⟩ γ r) :=
```

### Corollary 5.6 — `LISPowerLaw.Paper.cor5_6_key_estimates`

```lean
theorem cor5_6_key_estimates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ r : Set.Ioo (1 / 2 : ℝ) 1, ∃ δ : Set.Ioi (0 : ℝ),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t) (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
      (η : Ω → I → Set I) (_hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
      (_hη_meas : MeasurableSet[(MeasurableSpace.comap
        (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
        {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1}),
      ∀ ε : Set.Ioo (0 : ℝ) 1,
        let m := ⌊(δ : ℝ) * Real.log (1 / (ε : ℝ))⌋₊
        P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} ≤
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) ∧
          P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < (ε : ℝ)} ≤
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) :=
```

### Proposition 6.1 — `LISPowerLaw.Paper.prop6_1_convergence_in_probability`

```lean
theorem prop6_1_convergence_in_probability (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ β > betaStar ⟨p, hp0, hp1⟩,
      TendstoInMeasure P
        (fun (n : ℕ) (ω : Ω) =>
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ β)
        atTop (fun _ => (0 : ℝ)) :=
```

## Toolchain and build

Lean is pinned to `leanprover/lean4:v4.37.0`. Mathlib is pinned to `a9579791846fd8b9cadd516216c2092eeda99397`; all other dependencies are pinned in `lake-manifest.json`. Install the pinned toolchain with elan, then from the repository root:

```sh
lake exe cache get
lake build
```

The cache command fetches precompiled Mathlib artifacts. The build compiles the project and its root module.

## Shipped checks

Run each check from the repository root after the build:

```sh
python3 scripts/check_frozen_anchors.py --root . --manifest FROZEN_MANIFEST.json
modules=$(find LISPowerLaw -type f -name '*.lean' -print | sed 's#/#.#g; s#\.lean$##')
python3 scripts/axiom_check.py --root . --production-root-is-trusted-base $modules LISPowerLaw
python3 scripts/replay.py --root . --jobs 4 $modules LISPowerLaw
```

The guard checks every frozen declaration against its shipped hash manifest. The axiom check scans every library and test module for dependencies beyond the three standard axioms listed above. Kernel replay checks the same 962 modules, using at most four replay workers. The two Lean drivers in `scripts/` are part of the checkers and are not replayed. These commands were run on 2026-12-26 in a fresh copy of the files of release v1.1. `lake exe cache get` fetched the Mathlib artifacts. `lake build` finished with exit code 0 and no warnings (20,399 jobs), and the guard printed `FROZEN-ANCHOR GUARD OK`. With the module list above (961 modules plus the root `LISPowerLaw`), the axiom check printed `AXIOM_CHECK: PASS (4182)`, the number of declared constants it scanned (compiler-generated internal ones are not counted). Kernel replay printed `REPLAY: PASS (962 modules, 0 failed)`. It replayed 6,474 of the 6,475 declarations and skipped one compiler-generated unsafe declaration, `LISPowerLaw.Sign.ctorIdx._impl`. Release v1.2 changes no file of the library, no test and no script; it adds the statement file described next. GitHub runs the build and these three checks on every push to `main`.

### Statement file for Palomar

[Challenge.lean](Challenge.lean) states Theorem 1.1, Theorem 1.3 and Corollary 1.4 in one short file that imports only Mathlib. It is written for readers who want to check what is proved without reading the library. Its six theorems are stated with a deliberate `sorry`. [Solution.lean](Solution.lean) proves the same six statements from the library. Lean's comparator checks that `Solution.lean` proves these six statements, with the same definitions, using only the three standard axioms. In a fresh clone, on Linux with `bubblewrap` installed:

```sh
lake exe cache get
lake comparator
```

- The file defines λ_* and κ^* each as the infimum of the set of solutions of its own equation in (0, 1/2). For the parameters in the paper, the supporting theorems `lowerRoot_spec` and `kappaRoot_spec` say that this set has exactly one element, the number defined. The library defines the same numbers as `lambdaLower` and `kappaStar`, by a choice from existence and uniqueness theorems.
- The file defines the Brownian cographon as a relation, without a proof inside. The supporting theorem `cographonRel_symm_measurable` says that the relation is symmetric with Borel edge set. The library's `cographon` is a structure that contains this proof.
- `Solution.lean` proves that the two roots, both exponents and the sampled graphs are equal to those of the library.
- [formalization.yaml](formalization.yaml) describes the project for the registry, including how AI was used and what was reviewed.

The default `lake build` does not build `Challenge.lean` and `Solution.lean`. The command `lake comparator` does.

### What the files verify

- `LISPowerLaw/Tests/` contains four modules with examples and sanity checks kept from statement drafting. “Draft” in a filename describes the examples’ origin. They are outside the root import and are included in the build and both explicit module lists above.
- [FROZEN_MANIFEST.json](FROZEN_MANIFEST.json) records each declaration, its source and its approval. The guard recomputes whole-file hashes for definitions, the fixed prefix and suffix hashes around theorem proofs, and hashes in the definition closures. The separate `abi_sha256` fingerprints a canonical representation of kind, universe levels, type and, for definitions, value, with proof terms masked. The guard checks its format. The tools to regenerate that fingerprint are not included.
- [FROZEN_SUPPORT.json](FROZEN_SUPPORT.json) lists 13 supporting files, their declarations and SHA-256 digests. Readers can run `sha256sum` on each listed path and compare the bytes. No shipped checker reads this second manifest directly.
- Both manifests preserve the original provenance. Approval and ruling references under `docs/approvals/`, versions of drafts and generation tools, and source references under `Sources/` describe private records omitted from this distribution. The references document the review history and are unnecessary for running the checks.

### Limitations of the source comments

The Lean comments retain internal file numbers, proof labels, reviewer names and finding numbers. They refer to internal records by name and use terms such as “gate”, “seal audit”, “graph node” and “scratch”. Labels such as “DEVIATIONS entry C13” and “proposed DEVIATIONS entry”, finding numbers (E-…) and package or audit item numbers refer to the project’s internal records, whose numbering is separate from that of [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md), the authoritative record for this release. The frozen namespaces `Gates.W2` and `Gates.W3` are part of declaration names. The entire module comment in `Proofs/P2Mirror/Defs.lean` is historical, including the statements that package 2 awaits approval and that the file is never edited. Use the manifest for current status.

## What this does not claim

The paper's results are proved here, but several cited results are not formalized in their general form. The general renewal theorem with overshoot law (Bertoin–van Harn–Steutel, Theorem 1) is replaced by a Lean proof using Blackwell's renewal theorem and an exponential tilt. The general density-of-jumps result for subordinators with infinite Lévy measure (cited in the paper as Bertoin 1996, §I.5; see Erratum 7) is replaced by density of local minima of the excursion. Bertoin's general self-similar fragmentation result (2002, Corollary 2) and its Brownian-excursion example are replaced by a direct proof of the needed tagged-fragment consequences. The Lévy–Itô decomposition is formalized only for zero-drift subordinators with sigma-finite Lévy measure, and subordinator transience only as finiteness of each first-passage time. These are scope limits on cited background results, not assumptions in the sealed proofs. No claim is made about uniform separable permutations or uniform cographs, or that the exponents are optimal. Mathlib results are dependencies.

## Errata and deviations

For Borga, Da Silva and Gwynne, the [record](docs/ERRATA-AND-DEVIATIONS.md) lists **7 errata and 24 deviations**, with 22 clarifications counted separately. The errata were found in the corrected TeX that preceded v4. In v4, one is fixed (3), three are partly fixed (2, 5 and 6) and three are still present (1, 4 and 7). None changes the statement of a numbered result.

- Still in v4 (Erratum 1): the value 0.975 in the abstract and Figure 2 exceeds the rounding interval allowed by a numerical upper bound for β* at p = 1/2. The main results use the formula for β*.
- Partly fixed in v4 (Erratum 2): in the proof of Lemma 4.3 the other points must meet a threshold reduced by one, as v4 now writes. The two minima in (4.6) should be infima. The lemma is unchanged.
- In Remark 1.2, κ* is the unique solution of (1.5) in (0, 1/2), as v4 now states. Clarification 2 explains how this interval follows from the domain q > −1/2 of Φ in (2.4).

## License and citation

This repository, including its documentation, is licensed under the [Apache License 2.0](LICENSE). The [third-party notices](THIRD_PARTY_NOTICES.md) list the files derived from other projects and their terms. The paper and its figures are not included.

The author and responsible maintainer of the formalization is Jacopo Borga. Citation data are in [CITATION.cff](CITATION.cff). The paper is:

Jacopo Borga, William Da Silva and Ewain Gwynne. “Power-law bounds for increasing subsequences in Brownian separable permutons and homogeneous sets in Brownian cographons.” *Advances in Mathematics* **439** (2024), 109480. [doi:10.1016/j.aim.2023.109480](https://doi.org/10.1016/j.aim.2023.109480). [arXiv:2303.17030v4](https://arxiv.org/abs/2303.17030v4).
