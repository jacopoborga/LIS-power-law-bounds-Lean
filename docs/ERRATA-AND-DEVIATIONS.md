# Errata and deviations

The source is J. Borga, W. Da Silva and E. Gwynne, *Power-law bounds for increasing subsequences in Brownian separable permutons and homogeneous sets in Brownian cographons*, *Advances in Mathematics* 439 (2024), 109480, in the version [arXiv:2303.17030v4](https://arxiv.org/abs/2303.17030v4) (TeX SHA-256 `eb3278ecbe46c1e54cc0b8b1fddbc4f0178b6022c1e51af64b0caf5493fc243d`). Locations refer to v4. We have not compared its numbering with the journal version.

The formalization was written against the corrected TeX that the author supplied before v4 was posted (SHA-256 `d249168325c47a0444a475b145b99f9a739ca966a02b30784178a6d3fc155d77`). It has the same numbering as v4 and the same statements of the 22 numbered results. The errata below were found in that file. The table after them says which ones v4 fixes.

We count entries, grouping related occurrences. Errata include incorrect displays, misprints and incorrect citations. A supplied argument for a true step counts as a deviation, as do deliberate choices of statement or proof. Clarifications explain the intended reading and are listed separately, without adding to either count. None of the errata changes Theorem 1.1 on increasing subsequences, Theorem 1.3 on clique and independence numbers or Corollary 1.4 on homogeneous sets. Their proofs use only `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations | Clarifications |
|---|---|---:|---:|
| Borga, Da Silva and Gwynne | 7 (in v4: 1 fixed, 3 partly fixed, 3 still present) | 24 | 22 |

## Borga, Da Silva and Gwynne

### Errata

Each entry describes the TeX that preceded v4, and its first words give the status in v4. The links identify the relevant formal results or definitions. The numerical calculations, counterexamples and editorial diagnoses below are explanations in this record. They are not separate Lean theorems.

1. **Abstract and Figure 2, β* column.** *Still present in v4.* Numerical discrepancy. Both give 0.975 at p = 1/2. In Remark 1.2 take β = 0.152, δ = 0.169, γ = −0.378 and r = exp(−β). Bisection in (1.5) gives κ ≈ 0.08985682. The minimum of βδ and γδ + κ is 0.025688, giving β*(1/2) ≤ 0.974312, below the 0.9745 rounding threshold. Thus 0.975 remains an upper bound but is too large as a three-decimal approximation. The same rounding issue occurs at the other eight biases in Figure 2, as shown below. The theorems use the formula, without the table. See [`lambdaUpper`](../LISPowerLaw/Frozen/D43_lambdaUpper.lean), [`betaStar`](../LISPowerLaw/Frozen/D45_betaStar.lean).

2. **Lemma 4.3, proof, (4.6).** *Partly fixed in v4.* Incorrect Chernoff estimate. The other points must number at least $n^\zeta-1$, but the exponential uses $n^\zeta$, losing a factor $e^\gamma$. For ζ = 1 and n = 2 the printed objective tends to zero as γ tends to infinity. Even interpreting its minimum as an infimum gives probability at least one, although the second point can fall in the first point’s positive-length hitting cell with positive probability. At γ = 1 the corrected failure bound is $n e^{1-n^\zeta}(1+(e - 1)/n)^{n-1}\le n e^{e-n^\zeta}$. This proves the same lemma. See [`clm2_occupancy_bound`](../LISPowerLaw/Frozen/T164_clm2_occupancy_bound.lean).

3. **Lemma 4.4, proof and paragraph immediately following it.** *Fixed in v4.* Notation. Read $F^{[U]}$ in the proof as $F^U$. The next paragraph says that H splits $I^U(H)$. That is already the tagged child. The parent is $I^U(H^-)$, consistent with the displayed length difference. The formal split uses the tagged child and its sibling. Neither lemma needs a change. See [`clm3_H_finite`](../LISPowerLaw/Frozen/T171_clm3_H_finite.lean), [`positiveSplitTagPiece`](../LISPowerLaw/Frozen/D112_positiveSplitTagPiece.lean), [`positiveSplitSiblingPiece`](../LISPowerLaw/Frozen/D113_positiveSplitSiblingPiece.lean), [`positiveSplit_pieces_volume`](../LISPowerLaw/Frozen/T172_positiveSplit_pieces_volume.lean).

4. **§3.1, between (3.3) and (3.4).** *Still present in v4.* Missing indicator. The last density for the killing measure drops the restriction in the preceding expression. Multiply by $\mathbf{1}_{\{x\gt\log 2\}}$. Without it the density grows like $x^{-3/2}$ near zero, contradicting the finite total mass of $\Lambda^{\mathsf K}$ stated before (3.4). The formal measure keeps the restriction, so the estimates are unchanged. See [`levyMeasureKilling`](../LISPowerLaw/Frozen/D66_levyMeasureKilling.lean).

5. **Proposition 5.1, end of proof, and Proposition 5.4, proof, (5.16).** *Partly fixed in v4.* Typography. In the combination of the two estimates, read “m ≥ 00” as “m > 0”, the condition in the statements of Propositions 5.4 and 5.5. In the last maximum in (5.16), close the absolute value on the right child before closing the maximum. The formal estimates assume positive m. The zero case of the rounded index is separate (Clarification 6). See [`prop_first_step2`](../LISPowerLaw/Frozen/T133_prop_first_step2.lean), [`prop_second_step2`](../LISPowerLaw/Frozen/T134_prop_second_step2.lean), [`cor5_6_key_estimates`](../LISPowerLaw/Frozen/T203_cor5_6_key_estimates.lean).

6. **§1.1, signed excursion, and opening of §2.3.** *Partly fixed in v4.* Editorial misprints. The “pair” (e,s,p) has three components. Read “an” between the two exponent names as “and”. The excursion, signs and parameter are separate arguments. Neither correction changes a conclusion. See [`thm_upper_lower_perm`](../LISPowerLaw/Frozen/T46_thm_upper_lower_perm.lean).

7. **Lemma 4.4, proof, and §5.1 immediately after (5.9).** *Still present in v4.* Citation. Both references to Bertoin (1996), §I.5 point to exercises. For dense jumps in the first argument and Poisson counts in a jump band in the second, use the jump process in §I.1 with the Poisson facts in §0.5 of that book. The first conclusion follows by exhausting the jump sizes by finite-intensity sets with intensities tending to infinity on each rational time interval. Lean proves the needed excursion and counting results without assuming a general density theorem. See [`clm3_H_finite`](../LISPowerLaw/Frozen/T171_clm3_H_finite.lean), [`taggedXi_markedCount_increments`](../LISPowerLaw/Frozen/T124_taggedXi_markedCount_increments.lean), [`nthBalancedNegHeight_lt_top`](../LISPowerLaw/Frozen/T132_nthBalancedNegHeight_lt_top.lean).

#### Status of the errata in v4

| # | Location | In v4 |
|---:|---|---|
| 1 | Abstract and Figure 2, β* column | **Still present.** The abstract still gives 0.975 at p = 1/2 and the nine values in Figure 2 are unchanged. |
| 2 | Lemma 4.3, proof, (4.6) | **Partly fixed.** The exponential now uses $n^\zeta-1$, and the constants $c_1=e^e$, $c_2=1$ given in v4 are correct. Both occurrences of “min” over γ > 0 should be “inf”: for ζ = 1 and n = 2 the expression is $(1+e^{-\gamma})/2$, which decreases to 1/2 without reaching it. |
| 3 | Lemma 4.4, proof and next paragraph | **Fixed.** v4 writes $F^U$ in the proof and lets H split $I^U(H^-)$. |
| 4 | §3.1, between (3.3) and (3.4) | **Still present.** The last density for $\Lambda^{\mathsf K}$ has no indicator of $x\gt\log 2$. |
| 5 | Proposition 5.1, end of proof, and (5.16) | **Partly fixed.** The absolute values in (5.16) are closed correctly. The proof of Proposition 5.1 still reads “m ≥ 00”. |
| 6 | §1.1, signed excursion, and opening of §2.3 | **Partly fixed.** §2.3 now reads “and”. §1.1 still calls the triple (e,s,p) a “pair”. |
| 7 | Lemma 4.4, proof, and §5.1 after (5.9) | **Still present.** Both passages still cite Bertoin (1996), §I.5. |

#### Numerical check for Erratum 1

Each row uses r = exp(−β) and the root in (0, 1/2) from (1.5). The last column rounds the numerical value of 1 − min(βδ, γδ + κ) upward to six decimals. Each admissible choice gives an upper bound on β*, without requiring the optimizer. These are floating-point checks.

| p | Figure 2 | β | δ | γ | κ approximately | Upper estimate |
|---:|---:|---:|---:|---:|---:|---:|
| 0.1 | 0.959 | 0.19 | 0.2229 | −0.37 | 0.124827930 | 0.957649 |
| 0.2 | 0.963 | 0.18 | 0.2139 | −0.37 | 0.117648491 | 0.961498 |
| 0.3 | 0.967 | 0.18 | 0.1916 | −0.39 | 0.109214257 | 0.965512 |
| 0.4 | 0.971 | 0.18 | 0.1683 | −0.41 | 0.099285695 | 0.969718 |
| 0.5 | 0.975 | 0.152 | 0.169 | −0.378 | 0.089856821 | 0.974312 |
| 0.6 | 0.980 | 0.18 | 0.1182 | −0.43 | 0.072095872 | 0.978731 |
| 0.7 | 0.985 | 0.17 | 0.0966 | −0.45 | 0.059884435 | 0.983586 |
| 0.8 | 0.991 | 0.17 | 0.0663 | −0.49 | 0.043776654 | 0.988729 |
| 0.9 | 0.996 | 0.16 | 0.0364 | −0.49 | 0.023653693 | 0.994183 |

### Deviations

The entries marked **added hypothesis** impose explicit requirements beyond the literal wording. Entry 16 indicates where a conditional expression requires a positive denominator.

| # | Location | Kind | Lean statement |
|---:|---|---|---|
| 1 | Theorem 1.1, Theorem 1.3 and Corollary 1.4 | Probability spaces | `thm_upper_lower_perm` |
| 2 | §1.1, normalized Brownian excursion | Choice of law | `IsBrownianExcursion` |
| 3 | §1.1, signs at local minima | Measurable indexing | `MinSign` |
| 4 | §1.1, permutation sampling | Ties | `inducedPerm` |
| 5 | §1.2, graphons | Representatives | `Graphon01` |
| 6 | Theorem 1.1 and Theorem 1.3 | High probability | `thm_upper_lower_perm` |
| 7 | §1.2, (1.6) | Exceptional pairs | `cographonRel` |
| 8 | §2.2, Theorem 1.3 and Corollary 1.4 | **Added hypothesis** on graph samples | `thm_upper_lower_graphons` |
| 9 | §1.1 and §1.2, finite samples | Coupling across sizes | `thm_upper_lower_perm` |
| 10 | §1.1 and §2.2, random permutons | **Added hypothesis** on measurability | `thm_upper_lower_perm` |
| 11 | Lemma 2.1(a)–(d) | Interior minima | `lem2_1_a_local_minima` |
| 12 | Proposition 2.3 and §2.3 | Markov property | `IsAbsorbedPositiveSelfSimilarMarkov` |
| 13 | Lemma 2.1 and Lemma 2.2 | Separation of laws | `lem2_1_d_total_order` |
| 14 | Proposition 4.1 and Lemma 4.2 | Limits and quantifiers | `prop4_1_diverges_in_probability` |
| 15 | Lemma 2.5, (2.5) and (2.6) | Process class and moments | `IsSubordinatorWithDriftAndLevyMeasure` |
| 16 | Lemma 4.5 | Positive conditioning mass | `lem4_5_conditional` |
| 17 | Proposition 3.1, Proposition 3.3 and Proposition 3.4 | Uniform constants | `prop3_1_asymptotics` |
| 18 | Proposition 3.3 | Range of ζ | `prop3_3_asymptotics` |
| 19 | §5.1, Proposition 5.1 and Corollary 5.6 | Rules and optimizers | `IsDiscardingRule` |
| 20 | §3.1, §4 and §5.1, signed tags | **Added hypothesis** on tags | `prop3_1_asymptotics` |
| 21 | Proposition 2.3, Lemma 2.1(e), Lemma 2.5, Proposition 3.4, §5 and §6 | Alternative proofs | `prop2_3_self_similar_markov` |
| 22 | Corollary 1.4, deduction in §2.2 | Monotonicity supplement | `betaStar_monotone` |
| 23 | Remark 1.2 and Remark 3.2, (3.3) | Uniqueness supplement | `existsUnique_lambdaLower` |
| 24 | Proposition 3.4, proof around (3.14), and Proposition 4.1, proof after Lemma 4.5 | Stopping-height supplement | `branchingPast` |

1. **Theorem 1.1, Theorem 1.3 and Corollary 1.4.** Probability spaces. Quantify over every realization with the required laws. Separate existence proofs give an excursion and both sampling settings, so the law statements have actual instances. See [`thm_upper_lower_perm`](../LISPowerLaw/Frozen/T46_thm_upper_lower_perm.lean), [`thm_upper_lower_graphons`](../LISPowerLaw/Frozen/T47_thm_upper_lower_graphons.lean), [`cor_upper_lower_graphons`](../LISPowerLaw/Frozen/T48_cor_upper_lower_graphons.lean), [`exists_brownianExcursion`](../LISPowerLaw/Frozen/T34_exists_brownianExcursion.lean), [`exists_brownianSeparablePermuton_setup`](../LISPowerLaw/Frozen/T35_exists_brownianSeparablePermuton_setup.lean), [`exists_brownianCographon_setup`](../LISPowerLaw/Frozen/T36_exists_brownianCographon_setup.lean).

2. **§1.1, normalized Brownian excursion.** Choice of law. Use the law of the cyclic shift of a Brownian bridge at its first minimum, translated to start at zero. This fixes the normalization while allowing the excursion to live on any probability space. See [`IsBrownianExcursion`](../LISPowerLaw/Frozen/D11_IsBrownianExcursion.lean), [`vervaat`](../LISPowerLaw/Frozen/D10_vervaat.lean).

3. **§1.1, signs at local minima.** Measurable indexing. Use the first rational interval isolating each strict interior minimum. Distinct minima have distinct indices. Conditional on the excursion, their signs therefore have the required independent Bernoulli laws. See [`MinSign`](../LISPowerLaw/Frozen/D14_MinSign.lean), [`ratInterval`](../LISPowerLaw/Frozen/D12_ratInterval.lean).

4. **§1.1, permutation sampling.** Ties. Sort each coordinate with sample index breaking ties. This defines a permutation on every input. Uniform marginals make coordinate ties null, leaving the LIS law unchanged. See [`inducedPerm`](../LISPowerLaw/Frozen/D05_inducedPerm.lean), [`permLIS`](../LISPowerLaw/Frozen/D04_permLIS.lean).

5. **§1.2, graphons.** Representatives. Work with symmetric measurable binary representatives and the σ-algebra generated by finite homomorphism densities. This gives the sampled graph statistics needed here without constructing a metric quotient. See [`Graphon01`](../LISPowerLaw/Frozen/D23_Graphon01.lean), [`homDensity`](../LISPowerLaw/Frozen/D27_homDensity.lean), [`instMeasurableSpaceGraphon01`](../LISPowerLaw/Frozen/D28_instMeasurableSpaceGraphon01.lean).

6. **Theorem 1.1 and Theorem 1.3.** High probability. Require the outer probability of failure to tend to zero. On measurable events this is equivalent to success probability tending to one. It also controls failure without a separate measurability premise. See [`thm_upper_lower_perm`](../LISPowerLaw/Frozen/T46_thm_upper_lower_perm.lean), [`thm_upper_lower_graphons`](../LISPowerLaw/Frozen/T47_thm_upper_lower_graphons.lean).

7. **§1.2, (1.6).** Exceptional pairs. Use the plus value off the regular set as specified, and also on the diagonal or where there is no unique interior minimum. This gives a total representative and leaves independent diffuse samples unchanged almost surely. See [`cographonRel`](../LISPowerLaw/Frozen/D24_cographonRel.lean), [`cographon`](../LISPowerLaw/Frozen/D25_cographon.lean).

8. **§2.2, Theorem 1.3 and Corollary 1.4.** **Added hypothesis** on graph samples. Require independence of the uniforms from the generating pair (e,s). Independence from the graphon class alone need not control evaluations of a chosen representative at dependent points. Fresh product uniforms give the intended graph law. See [`thm_upper_lower_graphons`](../LISPowerLaw/Frozen/T47_thm_upper_lower_graphons.lean), [`cor_upper_lower_graphons`](../LISPowerLaw/Frozen/T48_cor_upper_lower_graphons.lean).

9. **§1.1 and §1.2, finite samples.** Coupling across sizes. Use prefixes of one infinite conditionally independent sequence for permutations and one infinite independent uniform sequence for graphs. Every conclusion uses only the finite sample laws, so this coupling leaves the claimed probabilities unchanged. See [`thm_upper_lower_perm`](../LISPowerLaw/Frozen/T46_thm_upper_lower_perm.lean), [`thm_upper_lower_graphons`](../LISPowerLaw/Frozen/T47_thm_upper_lower_graphons.lean).

10. **§1.1 and §2.2, random permutons.** **Added hypothesis** on measurability. Make evaluation measurability of e, weak-Borel measurability of the random probability measure M and measurability of each sample explicit. These binders specify the measurable structures needed to state conditional sampling. See [`thm_upper_lower_perm`](../LISPowerLaw/Frozen/T46_thm_upper_lower_perm.lean), [`IsCondIIDSample`](../LISPowerLaw/Frozen/D07_IsCondIIDSample.lean), [`sepPermuton`](../LISPowerLaw/Frozen/D20_sepPermuton.lean).

11. **Lemma 2.1(a)–(d).** Interior minima. Take local minima in the open interval. Both endpoints minimize the excursion at height zero, so including them would break distinctness. Density is still asserted throughout the closed interval. See [`lem2_1_a_local_minima`](../LISPowerLaw/Frozen/T182_lem2_1_a_local_minima.lean), [`lem2_1_b_unequal_durations`](../LISPowerLaw/Frozen/T183_lem2_1_b_unequal_durations.lean), [`lem2_1_c_unique_minimum`](../LISPowerLaw/Frozen/T184_lem2_1_c_unique_minimum.lean), [`lem2_1_d_total_order`](../LISPowerLaw/Frozen/T185_lem2_1_d_total_order.lean).

12. **Proposition 2.3 and §2.3.** Markov property. The formal statement uses the simple (ordinary) time-homogeneous Markov property for the natural filtration. For each fixed pair $s\le t$, absorption at zero means that almost surely $X_s=0$ implies $X_t=0$. The tagged path has the law started at one. The statement does not assert the strong Markov property. The representation and Laplace exponent have separate statements. See [`IsAbsorbedPositiveSelfSimilarMarkov`](../LISPowerLaw/Frozen/D181_IsAbsorbedPositiveSelfSimilarMarkov.lean), [`prop2_3_self_similar_markov`](../LISPowerLaw/Frozen/T189_prop2_3_self_similar_markov.lean), [`prop2_3_law_tagged`](../LISPowerLaw/Frozen/T119_prop2_3_law_tagged.lean), [`prop2_3_laplace_exponent`](../LISPowerLaw/Frozen/T190_prop2_3_laplace_exponent.lean).

13. **Lemma 2.1 and Lemma 2.2.** Separation of laws. Only part (d) of Lemma 2.1 needs signs. The other parts are proved for the excursion alone. Lemma 2.2 gives two separate distributional identities and imposes no joint coupling of their comparison permutations. See [`lem2_1_d_total_order`](../LISPowerLaw/Frozen/T185_lem2_1_d_total_order.lean), [`lem2_1_e_hausdorff_dimension`](../LISPowerLaw/Frozen/T186_lem2_1_e_hausdorff_dimension.lean), [`lem2_2_clique_law`](../LISPowerLaw/Frozen/T187_lem2_2_clique_law.lean), [`lem2_2_independent_law`](../LISPowerLaw/Frozen/T188_lem2_2_independent_law.lean).

14. **Proposition 4.1 and Lemma 4.2.** Limits and quantifiers. Express divergence by vanishing probability that the ratio is at most K, for every real K. For each positive n set ε = 1/n and use one full-measure event for all surviving disjoint subfamilies of that sample. See [`prop4_1_diverges_in_probability`](../LISPowerLaw/Frozen/T191_prop4_1_diverges_in_probability.lean), [`lem4_2_increasing_permutation`](../LISPowerLaw/Frozen/T192_lem4_2_increasing_permutation.lean).

15. **Lemma 2.5, (2.5) and (2.6).** Process class and moments. Use an unkilled process with nonnegative drift and nonzero Lévy measure. Exclude the driftless compound Poisson lattice case. Require the value at $-a_*$ and integrability of $e^{a_*x}-1$ and $xe^{a_*x}$ against the Lévy measure. This allows endpoint moments without analytic continuation through the endpoint. Both the equivalence and upper bound are proved. See [`IsSubordinatorWithDriftAndLevyMeasure`](../LISPowerLaw/Frozen/D193_IsSubordinatorWithDriftAndLevyMeasure.lean), [`IsNonArithmeticLevyPair`](../LISPowerLaw/Frozen/D194_IsNonArithmeticLevyPair.lean), [`lem2_5_asymptotics`](../LISPowerLaw/Frozen/T196_lem2_5_asymptotics.lean).

16. **Lemma 4.5.** Positive conditioning mass. State the conditional bound when $P(H\lt\infty)\gt 0$. The supporting inequality multiplies through by this probability, remaining valid at zero. This avoids assigning a conditional law on an impossible event. See [`lem4_5_conditional`](../LISPowerLaw/Frozen/T200_lem4_5_conditional.lean), [`clm4_child_occupancy`](../LISPowerLaw/Frozen/T173_clm4_child_occupancy.lean).

17. **Proposition 3.1, Proposition 3.3 and Proposition 3.4.** Uniform constants. Choose each positive asymptotic constant after p and, where applicable, ζ, but before the probability space and sample data. This makes uniformity across realizations explicit. The results include the exact equivalences. See [`prop3_1_asymptotics`](../LISPowerLaw/Frozen/T197_prop3_1_asymptotics.lean), [`prop3_3_asymptotics`](../LISPowerLaw/Frozen/T198_prop3_3_asymptotics.lean), [`prop3_4_asymptotics`](../LISPowerLaw/Frozen/T199_prop3_4_asymptotics.lean).

18. **Proposition 3.3.** Range of ζ. The formal statements keep the opening assumption $\zeta\ge 0$ throughout. This includes the printed implication that if $\zeta\gt-\lambda_*(p)$, the second bound holds for every $\varepsilon\gt 0$. Since $\lambda_*(p)\gt 0$, the premise follows from the opening assumption. No extension of the bound to $-\lambda_*(p)\lt\zeta\lt 0$ is claimed. See [`prop3_3_asymptotics`](../LISPowerLaw/Frozen/T198_prop3_3_asymptotics.lean), [`prop_first_moment_estimate`](../LISPowerLaw/Frozen/T154_prop_first_moment_estimate.lean).

19. **§5.1, Proposition 5.1 and Corollary 5.6.** Rules and optimizers. Index choices by locations of minus minima. Require pointwise validity and joint measurability of membership in a discarded piece with respect to the signed path and spatial variables. The corollary selects one pair uniformly in the rule and tag. The two supporting estimates work for every attaining pair. See [`IsDiscardingRule`](../LISPowerLaw/Frozen/D103_IsDiscardingRule.lean), [`NotDiscardedAbove`](../LISPowerLaw/Frozen/D195_NotDiscardedAbove.lean), [`prop5_1_discarding_bound`](../LISPowerLaw/Frozen/T201_prop5_1_discarding_bound.lean), [`cor5_6_key_estimates`](../LISPowerLaw/Frozen/T203_cor5_6_key_estimates.lean), [`cor_key_estimates_survival`](../LISPowerLaw/Frozen/T135_cor_key_estimates_survival.lean), [`cor_key_estimates_fragment`](../LISPowerLaw/Frozen/T136_cor_key_estimates_fragment.lean).

20. **§3.1, §4 and §5.1, signed tags.** **Added hypothesis** on tags. In signed single-tag statements require the uniform tag to be independent of (e,s). Equation (2.2) requires only independence from e for the unsigned process. A fair sign could otherwise depend on which half contains the tag. Independence gives the marking law used in §3.1. See [`prop3_1_asymptotics`](../LISPowerLaw/Frozen/T197_prop3_1_asymptotics.lean), [`prop3_3_asymptotics`](../LISPowerLaw/Frozen/T198_prop3_3_asymptotics.lean), [`clm3_H_finite`](../LISPowerLaw/Frozen/T171_clm3_H_finite.lean), [`prop5_1_discarding_bound`](../LISPowerLaw/Frozen/T201_prop5_1_discarding_bound.lean).

21. **Proposition 2.3, Lemma 2.1(e), Lemma 2.5, Proposition 3.4, §5 and §6.** Alternative proofs. Use direct arguments for the needed laws and estimates, described below. The numbered conclusions are retained. Several more general background theorems are outside the resulting scope. See [`prop2_3_self_similar_markov`](../LISPowerLaw/Frozen/T189_prop2_3_self_similar_markov.lean), [`lem2_1_e_hausdorff_dimension`](../LISPowerLaw/Frozen/T186_lem2_1_e_hausdorff_dimension.lean), [`lem2_5_asymptotics`](../LISPowerLaw/Frozen/T196_lem2_5_asymptotics.lean), [`prop3_4_asymptotics`](../LISPowerLaw/Frozen/T199_prop3_4_asymptotics.lean), [`cor5_6_key_estimates`](../LISPowerLaw/Frozen/T203_cor5_6_key_estimates.lean), [`prop6_1_convergence_in_probability`](../LISPowerLaw/Frozen/T204_prop6_1_convergence_in_probability.lean).

22. **Corollary 1.4, deduction in §2.2.** Monotonicity supplement. For fixed γ and r the right side of (5.5) increases toward zero with p. Since Φ increases, κ decreases. The minimum and suprema in (5.4) preserve the non-increasing dependence of the upper λ on p. Thus β* is non-decreasing, which gives the upper tail at the larger of p and 1−p without an extra premise. See [`betaStar_monotone`](../LISPowerLaw/Frozen/T59_betaStar_monotone.lean), [`cor_upper_lower_graphons`](../LISPowerLaw/Frozen/T48_cor_upper_lower_graphons.lean).

23. **Remark 1.2 and Remark 3.2, (3.3).** Uniqueness supplement. Remark 1.2 gives the unnumbered equation $\Phi^{\mathsf S}(-\lambda_*(p))=-2(1-p)\sqrt{2/\pi}$ for the lower root. By (3.4), the right-hand side equals $-\lambda(p)$. In (3.3) the integrand increases strictly with q for positive jump sizes and the measure is nonzero. This supplies uniqueness in addition to the continuity and endpoint argument of Remark 3.2. See [`existsUnique_lambdaLower`](../LISPowerLaw/Frozen/T31_existsUnique_lambdaLower.lean), [`lambdaLower`](../LISPowerLaw/Frozen/D37_lambdaLower.lean).

24. **Proposition 3.4, proof around (3.14), and Proposition 4.1, proof after Lemma 4.5.** Stopping-height supplement. Include the capped path and revealed signs in the past. At a stopping height, normalized excursions in distinct live cells have independent signed laws with fresh uniform relative tags. This justifies conditioning at separation and at the selected positive split without a new assumption in either proposition. See [`branchingPast`](../LISPowerLaw/Frozen/D101_branchingPast.lean), [`excursion_strong_branching`](../LISPowerLaw/Frozen/T128_excursion_strong_branching.lean), [`prop3_4_asymptotics`](../LISPowerLaw/Frozen/T199_prop3_4_asymptotics.lean), [`prop4_1_diverges_in_probability`](../LISPowerLaw/Frozen/T191_prop4_1_diverges_in_probability.lean).

### Clarifications

1. **Remark 1.2 and §4.** The endpoint limits and strict increase of the lower exponent are stated without proof there. For the needed inequality $\alpha_*\gt 1/2$ it suffices that the lower root is less than 1/2, by (1.4) and Remark 3.2.
2. **Remark 1.2, (1.5).** For $0\lt p\lt 1$, $\gamma\lt 0$ and $1/2\lt r\lt 1$, $\kappa^*_{\gamma,r}(p)$ is the unique solution of (1.5) in $(0,1/2)$. v4 states this interval explicitly; the earlier text said only “positive”. Equation (2.4) defines Φ for $q\gt-1/2$. With $q=-\kappa$ and $\kappa\gt 0$, this gives exactly that interval. The discussion after (5.5) uses the monotonicity and limits in Remark 2.4. On the full domain of the Gamma formula, a floating-point calculation gives another positive root at κ ≈ 1.0722 for p = 1/2, γ = −1 and r = 0.8. The exponent $\Phi^{\mathsf S}$ in (3.3) has the same domain, so the lower root $\lambda_*(p)$ also lies in $(0,1/2)$. See [`PhiGamma`](../LISPowerLaw/Frozen/D32_PhiGamma.lean), [`existsUnique_kappaStar`](../LISPowerLaw/Frozen/T33_existsUnique_kappaStar.lean), [`kappaStar`](../LISPowerLaw/Frozen/D40_kappaStar.lean), [`kappaStar_spec`](../LISPowerLaw/Frozen/S41_kappaStar_spec.lean), [`kappaStar_unique`](../LISPowerLaw/Frozen/S41_kappaStar_spec.lean), [`PhiS`](../LISPowerLaw/Frozen/D30_PhiS.lean), [`existsUnique_lambdaLower`](../LISPowerLaw/Frozen/T31_existsUnique_lambdaLower.lean).
3. **Theorem 1.1.** If the lower exponent exceeded the upper one, choose two intermediate exponents in reverse order. Proposition 4.1 and Proposition 6.1 would then force incompatible bounds with high probability on the same sample. Deviation 1 supplies a realization.
4. **Proposition 5.5, proof.** The Laplace formula in Revuz–Yor XII.1.12 uses nonnegative input. The signed exponential here needs integrability of $\lvert e^f - 1\rvert$ against the intensity. See [`taggedMarkedJumps_exponential_formula`](../LISPowerLaw/Frozen/T125_taggedMarkedJumps_exponential_formula.lean). The first passage is almost surely finite.
5. **Proposition 3.4, proof, (3.14).** Survival up to separation depends on earlier signs. Cell histories alone need enlargement by this information, as in Deviation 24.
6. **Corollary 5.6.** The floor can give m = 0. For an attaining pair, $\lambda^*\le\beta_0\delta$ and $\beta_0\lt\log 2$. When $\varepsilon\gt e^{-1/\delta}$, $2\varepsilon^{\lambda^*}\gt 1$, so both bounds hold without applying Proposition 5.4 or Proposition 5.5 at zero.
7. **Lemma 4.5.** For δ ≥ 1/2 the tagged child would have length greater than 1/2 and the other at least 1/2. There is no such split. See Deviation 16.
8. **§5.1 after (5.9) and Proposition 5.5, proof.** Non-strict balance gives the closed jump band $[-\log r,-\log(1-r)]$. Its endpoints have zero Lévy mass. For the actual parent length use the full pre-jump process ξ. The minus component selects the jumps.
9. **Lemma 2.1(a), §1.4 and §5.1.** Interior minima give unambiguous height indexing. See Deviation 11.
10. **Lemma 2.1(e), proof.** Start the running minima at rational times strictly between zero and one. Starting at an endpoint gives only endpoint records in the direction into the interval.
11. **§1.2, graphon conventions.** Cut distance can be a pseudometric modulo invertible relabelings. A metric requires identifying distance-zero objects. On the null axes the displayed step kernel needs an arbitrary value to avoid index zero.
12. **§1.4 and (5.10).** The ordered set consists of times in the unit interval, as in the lower-bound strategy and as v4 writes throughout. The earlier text wrote the unit square in one place. Compare orders on regular points. Survival includes the mth balanced split.
13. **Equation (2.2) and §3.1.** For signed sampling, the tag must also be independent of the marks jointly with the path. See Deviation 20.
14. **Lemma 2.5.** An open analytic neighborhood of the endpoint would already give a finite derivative there. Deviation 15 spells out the endpoint conditions actually used.
15. **Lemma 2.5, proof.** Consistent tilted finite-time laws need not extend on an arbitrary original sample space. Carry out the change of law on path space.
16. **Proposition 3.1 and Proposition 3.3.** For ε ≥ 1 the level −log ε is outside the positive-level estimate in Lemma 2.5. The left sides are at most one and the upper bounds at least one.
17. **Proposition 3.4, proof.** If X is the conditional one-tag survival probability given the signed excursion, joint survival has probability $\mathbb E[X^2]\ge(\mathbb E X)^2$. Proposition 3.1 thus supplies strict positivity of the limiting constant.
18. **Proposition 5.1 and Corollary 5.6.** The measurable choice of a discarding rule is expressed by joint membership measurability, as in Deviation 19.
19. **Lemma 5.3, proof.** Use the bound variable γ in the root inside each supremum where the subscript γₙ appears. Passing to the limit requires continuity of the optimized value. Locally $\delta\ge d\gt 0$ and $\kappa\lt 1/2$, so $\gamma\delta+\kappa\le\gamma d+1/2$ for γ < 0, and sufficiently negative γ can be discarded uniformly. Extend to γ = 0 by continuity and maximize on a compact interval.
20. **Proposition 5.4, proof.** Condition using the partition into pre-split parents to justify uniformity inside the selected parent. Start the iteration with $P(A_1)\le r$ to avoid undefined index-zero terms.
21. **Proposition 6.1, Steps 0 and 1.** Use uniforms independent of the signed excursion and a fixed measurable tie-break among longest subsequences. See [`step1_lis_index_choice`](../LISPowerLaw/Frozen/T138_step1_lis_index_choice.lean).
22. **Proposition 6.1, Steps 4 and 5.** Include length exactly ε in the interval split, keep the ceiling in the number of mesh intervals and clip the last cell to the unit interval. Its occupancy is dominated by a binomial count with parameters n and ε. See [`gridCell`](../LISPowerLaw/Frozen/D110_gridCell.lean), [`grid_cover_lemma`](../LISPowerLaw/Frozen/T144_grid_cover_lemma.lean), [`chern_bnd`](../LISPowerLaw/Frozen/T146_chern_bnd.lean).

## Proof route

For Proposition 2.3 the proof starts from a tagged Brownian bridge and first-passage decompositions to obtain branching and the tagged law directly. Lemma 2.1(e) uses a Hölder image for the lower dimension bound. Lemma 2.5 uses exponential tilting and Blackwell renewal. Proposition 3.4 uses a sandwich estimate for the two-tag asymptotic. Parts of §5 and §6 use pathwise counting and Fubini in place of conditional expectation arguments. Density of excursion minima supplies the required splitting events. The [correspondence](CORRESPONDENCE.md) distinguishes exact asymptotics from auxiliary bounds sufficient for the main results.

## Outside scope

The additional claims of Remark 1.2, including numerical approximations, endpoint limits and strict monotonicity, are outside the numbered results. So are Remark 1.8, Remark 1.9, Remark 1.10, Remark 2.4, Remark 2.6, Remark 3.2 and Remark 5.7 as complete remarks, even when particular formulas are proved. Conjecture 1.5, Conjecture 1.6 and Conjecture 1.7 are excluded. There is no claim of optimality or of corresponding results for uniform separable permutations or uniform cographs.

The general renewal theorem with overshoot law, the general density-of-jumps theorem, and the general self-similar fragmentation theorem and its Brownian example are not claimed. Lévy–Itô is used only for zero-drift subordinators with σ-finite Lévy measure. Transience is needed only as almost sure finiteness of first passages.

## Pinned sources used only as references

None. The paper in version v4 is the primary source. The background citations above explain proof choices and are not additional targets of this correspondence.
