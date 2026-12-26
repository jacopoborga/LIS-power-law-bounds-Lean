-- Copyright 2026 Jacopo Borga. Released under the Apache License 2.0; see the file LICENSE.
module

public import LISPowerLaw.Frozen.T46_thm_upper_lower_perm
public import LISPowerLaw.Frozen.T47_thm_upper_lower_graphons
public import LISPowerLaw.Frozen.T48_cor_upper_lower_graphons

/-!
# Proofs of the statements in `Challenge.lean`

The library `LISPowerLaw` proves Theorem 1.1, Theorem 1.3 and Corollary 1.4 under the names
`thm_upper_lower_perm`, `thm_upper_lower_graphons` and `cor_upper_lower_graphons`. `Challenge.lean`
states the same results in a self-contained form. This file derives that form from the library.

* The excursion, the signs, the permuton, the relation `cographonRel` and the graph and permutation
  statistics in `Challenge.lean` are copies of the library's definitions, under the same names. They
  are imported here. The comparator follows the six statements into these definitions and checks
  that they agree in both files.
* `IsSignedExcursion`, `cographonGraph` and the exponents are defined in `Challenge.lean` and
  repeated here word for word. The library defines the two roots by a choice from existence and
  uniqueness theorems, on subtypes that carry the range conditions, and it defines the cographon as
  a structure that contains a measurability proof. The lemmas `lowerRoot_eq`, `kappaRoot_eq`,
  `lowerExponent_eq`, `upperExponent_eq` and `cographonGraph_eq` show that both versions agree.
-/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-! ### Definitions repeated from `Challenge.lean` -/

/-- `(e, s)` is a signed excursion with parameter `p` under `P` (§1.1): `e` is a normalized Brownian
excursion, and `s 0, s 1, …` are i.i.d. signs, `⊕` with probability `p`, independent of `e`.
`MinSign` attaches the signs to the local minima of `e`. -/
structure IsSignedExcursion {Ω : Type*} [MeasurableSpace Ω] (p : I) (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) : Prop where
  /-- Each `e(t)` is a random variable. -/
  measurable : ∀ t : I, Measurable fun ω => e ω t
  /-- `e` is a normalized Brownian excursion. -/
  excursion : IsBrownianExcursion e P
  /-- The signs are i.i.d. with `P(⊕) = p` and `P(⊖) = 1 - p`. -/
  signs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P
  /-- The signs are independent of `e`. -/
  indep : IndepFun (fun ω t => e ω t) s P

/-- The graph on `{0, …, n-1}` sampled from the Brownian cographon at the points `u` (§1.2):
distinct `i` and `j` are adjacent if and only if `W_p(u i, u j) = 1`. -/
def cographonGraph {n : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign) (u : Fin n → I) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ cographonRel f s (u i) (u j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2.1, h'.1, h'.2.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `Φ^S(q) = ∫_0^∞ (1 - e^{-qx}) (1_{x ≤ log 2} + p 1_{x > log 2}) 2eˣ / √(2π(eˣ - 1)³) dx`, used
for `q > -1/2`, where the integral converges. -/
noncomputable def laplaceS (p q : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) * (if x ≤ Real.log 2 then 1 else p) *
    (2 * Real.exp x / √(2 * Real.pi * (Real.exp x - 1) ^ 3))

/-- `λ_*(p)` for `0 < p < 1`: the solution `l ∈ (0, 1/2)` of `Φ^S(-l) = -2(1-p)√(2/π)`. -/
noncomputable def lowerRoot (p : ℝ) : ℝ :=
  sInf {l ∈ Set.Ioo (0 : ℝ) (1 / 2) | laplaceS p (-l) = -(2 * (1 - p) * √(2 / Real.pi))}

/-- The lower exponent `α_*(p) = 1 - λ_*(p)` of (1.4). -/
noncomputable def lowerExponent (p : ℝ) : ℝ := 1 - lowerRoot p

/-- `Φ(q) = 2√2 Γ(q + 1/2) / Γ(q)`, used for `q > -1/2`. -/
noncomputable def laplace (q : ℝ) : ℝ := 2 * √2 * Real.Gamma (q + 1 / 2) / Real.Gamma q

/-- The left side of equation (1.5): `Φ(-k) - 2(1-p)(1-e^γ)√(2/π) (r⁻¹-2)/√(r⁻¹-1)`. -/
noncomputable def kappaEquation (p γ r k : ℝ) : ℝ :=
  laplace (-k) - 2 * (1 - p) * (1 - Real.exp γ) * √(2 / Real.pi) * (r⁻¹ - 2) / √(r⁻¹ - 1)

/-- `κ^*_{γ,r}(p)` for `0 < p < 1`, `γ < 0`, `1/2 < r < 1`: the solution `k ∈ (0, 1/2)` of (1.5). -/
noncomputable def kappaRoot (p γ r : ℝ) : ℝ :=
  sInf {k ∈ Set.Ioo (0 : ℝ) (1 / 2) | kappaEquation p γ r k = 0}

/-- The upper exponent `β^*(p) = 1 - λ^*(p)`, where `λ^*(p)` is the supremum over `0 < β < log 2`
and `δ > 0` of `min {βδ, sup_{γ < 0} (γδ + κ^*_{γ,r}(p))}` with `r = e^{-β} ∈ (1/2, 1)`. All suprema
are over nonempty sets bounded above by `1/2`, since `γδ < 0` and `κ^* < 1/2`. -/
noncomputable def upperExponent (p : ℝ) : ℝ :=
  1 - ⨆ (β : Set.Ioo 0 (Real.log 2)) (δ : Set.Ioi (0 : ℝ)),
    min ((β : ℝ) * δ) (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaRoot p γ (Real.exp (-β)))

/-! ### Agreement with the library -/

/-- The sampled graph is the library's graph sampled from the graphon `cographon f s`. -/
theorem cographonGraph_eq {n : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign) (u : Fin n → I) :
    cographonGraph f s u = sampledGraph (cographon f s) u := rfl

/-- `Φ^S` agrees with the library's `PhiS` on its domain. -/
theorem laplaceS_eq (p : Set.Ioo (0 : ℝ) 1) (q : Set.Ioi (-(1 / 2 : ℝ))) :
    laplaceS p q = PhiS p q := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  by_cases h : x ≤ Real.log 2
  · simp [h, hx0]
  · simp [h, not_le.mp h]

/-- The only solution in `(0, 1/2)` of the equation for `λ_*(p)` is `lambdaLower p`. -/
theorem lowerRoot_set_eq (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    {l ∈ Set.Ioo (0 : ℝ) (1 / 2) | laplaceS p (-l) = -(2 * (1 - p) * √(2 / Real.pi))} =
      {lambdaLower ⟨p, hp⟩} := by
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, h⟩
    exact lambdaLower_unique ⟨p, hp⟩ l hl
      ((laplaceS_eq ⟨p, hp⟩ ⟨-l, neg_lt_neg hl.2⟩).symm.trans h)
  · rintro rfl
    obtain ⟨hl, h⟩ := lambdaLower_spec ⟨p, hp⟩
    exact ⟨hl, (laplaceS_eq ⟨p, hp⟩ ⟨-lambdaLower ⟨p, hp⟩, neg_lt_neg hl.2⟩).trans h⟩

/-- `λ_*(p)` agrees with the library's `lambdaLower`. -/
theorem lowerRoot_eq (p : ℝ) (hp : p ∈ Set.Ioo 0 1) : lowerRoot p = lambdaLower ⟨p, hp⟩ := by
  rw [lowerRoot, lowerRoot_set_eq p hp, csInf_singleton]

/-- `α_*(p)` agrees with the library's `alphaStar`. -/
theorem lowerExponent_eq (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    lowerExponent p = alphaStar ⟨p, hp⟩ := by
  rw [lowerExponent, lowerRoot_eq p hp, alphaStar]

/-- The only solution of (1.5) in `(0, 1/2)` is the library's `kappaStar p γ r`. -/
theorem kappaRoot_set_eq (p γ r : ℝ) (hp : p ∈ Set.Ioo 0 1) (hγ : γ < 0)
    (hr : r ∈ Set.Ioo (1 / 2) 1) :
    {k ∈ Set.Ioo (0 : ℝ) (1 / 2) | kappaEquation p γ r k = 0} =
      {kappaStar ⟨p, hp⟩ ⟨γ, hγ⟩ ⟨r, hr⟩} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk, h⟩
    exact kappaStar_unique ⟨p, hp⟩ ⟨γ, hγ⟩ ⟨r, hr⟩ k hk h
  · rintro rfl
    obtain ⟨hk, h⟩ := kappaStar_spec ⟨p, hp⟩ ⟨γ, hγ⟩ ⟨r, hr⟩
    exact ⟨hk, h⟩

/-- `κ^*_{γ,r}(p)` agrees with the library's `kappaStar`. -/
theorem kappaRoot_eq (p γ r : ℝ) (hp : p ∈ Set.Ioo 0 1) (hγ : γ < 0)
    (hr : r ∈ Set.Ioo (1 / 2) 1) :
    kappaRoot p γ r = kappaStar ⟨p, hp⟩ ⟨γ, hγ⟩ ⟨r, hr⟩ := by
  rw [kappaRoot, kappaRoot_set_eq p γ r hp hγ hr, csInf_singleton]

/-- `β^*(p)` agrees with the library's `betaStar`. -/
theorem upperExponent_eq (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    upperExponent p = betaStar ⟨p, hp⟩ := by
  have h (β : Set.Ioo 0 (Real.log 2)) (γ : Set.Iio (0 : ℝ)) :
      kappaRoot p γ (Real.exp (-β)) = kappaStar ⟨p, hp⟩ γ (expNeg β) :=
    kappaRoot_eq p γ _ hp γ.2 (expNeg β).2
  simp only [upperExponent, betaStar, lambdaUpper, h]

/-! ### The compared statements -/

theorem cographonRel_symm_measurable (f : C(I, ℝ)) (s : ℕ → Sign) :
    (∀ x y, cographonRel f s x y → cographonRel f s y x) ∧
      MeasurableSet {q : I × I | cographonRel f s q.1 q.2} :=
  ⟨(cographon f s).symm, (cographon f s).measurableSet⟩

theorem lowerRoot_spec (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    {l ∈ Set.Ioo (0 : ℝ) (1 / 2) | laplaceS p (-l) = -(2 * (1 - p) * √(2 / Real.pi))} =
      {lowerRoot p} := by
  rw [lowerRoot_set_eq p hp, lowerRoot_eq p hp]

theorem kappaRoot_spec (p γ r : ℝ) (hp : p ∈ Set.Ioo 0 1) (hγ : γ < 0)
    (hr : r ∈ Set.Ioo (1 / 2) 1) :
    {k ∈ Set.Ioo (0 : ℝ) (1 / 2) | kappaEquation p γ r k = 0} = {kappaRoot p γ r} := by
  rw [kappaRoot_set_eq p γ r hp hγ hr, kappaRoot_eq p γ r hp hγ hr]

theorem theorem_1_1 (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (h : IsSignedExcursion p P e s)
    (M : Ω → ProbabilityMeasure (I × I)) (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (Z : ℕ → Ω → I × I) (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    (1 / 2 < lowerExponent p ∧ lowerExponent p ≤ upperExponent p ∧ upperExponent p < 1) ∧
    ∀ α < lowerExponent p, ∀ β > upperExponent p,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ permLIS (inducedPerm fun i : Fin n => Z i ω) ∧
        permLIS (inducedPerm fun i : Fin n => Z i ω) ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  rw [lowerExponent_eq p ⟨hp0, hp1⟩, upperExponent_eq p ⟨hp0, hp1⟩]
  exact thm_upper_lower_perm p hp0 hp1 P e s M Z h.measurable h.excursion h.signs h.indep hM_meas hM
    hZ_meas hZ

theorem theorem_1_3 (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (h : IsSignedExcursion p P e s) (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    (∀ α < lowerExponent p, ∀ β > upperExponent p, Tendsto (fun n : ℕ => P {ω |
      ¬ ((n : ℝ) ^ α ≤ (cographonGraph (e ω) (s ω) fun i : Fin n => U i ω).cliqueNum ∧
        (cographonGraph (e ω) (s ω) fun i : Fin n => U i ω).cliqueNum ≤ (n : ℝ) ^ β)})
      atTop (𝓝 0)) ∧
    ∀ α < lowerExponent (1 - (p : ℝ)), ∀ β > upperExponent (1 - p), Tendsto (fun n : ℕ => P {ω |
      ¬ ((n : ℝ) ^ α ≤ (cographonGraph (e ω) (s ω) fun i : Fin n => U i ω).indepNum ∧
        (cographonGraph (e ω) (s ω) fun i : Fin n => U i ω).indepNum ≤ (n : ℝ) ^ β)})
      atTop (𝓝 0) := by
  rw [lowerExponent_eq p ⟨hp0, hp1⟩, upperExponent_eq p ⟨hp0, hp1⟩,
    lowerExponent_eq (1 - p) ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
    upperExponent_eq (1 - p) ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩]
  exact thm_upper_lower_graphons p hp0 hp1 P e s U h.measurable h.excursion h.signs hU h.indep
    hU_ind

theorem corollary_1_4 (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (h : IsSignedExcursion p P e s) (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    ∀ α < lowerExponent (max (p : ℝ) (1 - p)), ∀ β > upperExponent (max (p : ℝ) (1 - p)),
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤ homogeneousNum (cographonGraph (e ω) (s ω) fun i : Fin n => U i ω) ∧
          homogeneousNum (cographonGraph (e ω) (s ω) fun i : Fin n => U i ω) ≤ (n : ℝ) ^ β)})
        atTop (𝓝 0) := by
  have hq : max (p : ℝ) (1 - p) ∈ Set.Ioo 0 1 :=
    ⟨lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩
  rw [lowerExponent_eq _ hq, upperExponent_eq _ hq]
  exact cor_upper_lower_graphons p hp0 hp1 P e s U h.measurable h.excursion h.signs hU h.indep
    hU_ind

end LISPowerLaw
