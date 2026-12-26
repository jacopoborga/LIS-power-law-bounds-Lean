-- Copyright 2026 Jacopo Borga. Released under the Apache License 2.0; see the file LICENSE.
module

public import Mathlib

/-!
# Power-law bounds for Brownian separable permutons and cographons

Statements of Theorem 1.1, Theorem 1.3 and Corollary 1.4 of J. Borga, W. Da Silva and E. Gwynne,
*Power-law bounds for increasing subsequences in Brownian separable permutons and homogeneous sets
in Brownian cographons*, Adv. Math. 439 (2024), 109480. Numbers refer to arXiv:2303.17030v4.

Let `0 < p < 1`. A signed excursion is a normalized Brownian excursion `e` with independent signs at
its local minima, `⊕` with probability `p` and `⊖` with probability `1 - p`. It defines a random
permuton `μ_p` and a random graphon `W_p`. There are explicit exponents
`1/2 < α_*(p) ≤ β^*(p) < 1` such that, for all real `α < α_*(p)` and `β > β^*(p)`, with probability
tending to one as `n → ∞`:

* `theorem_1_1`: the longest increasing subsequence of the permutation induced by `n` points sampled
  from `μ_p` has length between `n^α` and `n^β`;
* `theorem_1_3`: the largest clique of the graph on `n` vertices sampled from `W_p` has size
  between `n^α` and `n^β`, and so does its largest independent set, with `1 - p` for `p`;
* `corollary_1_4`: so does the largest homogeneous set of this graph, with `max p (1 - p)` for `p`.

**Supporting statements.** Three objects need a fact to be what the paper says they are. No
definition below assumes such a fact. Each is a separate theorem, compared like the main results.

* `λ_*(p)` and `κ^*_{γ,r}(p)` are "the only solution" of an equation. They are defined below as the
  infimum of the set of solutions in `(0, 1/2)`. `lowerRoot_spec` and `kappaRoot_spec` say that this
  set is exactly `{λ_*(p)}`, respectively `{κ^*_{γ,r}(p)}`: a solution exists, it is unique, and it
  is the number defined below.
* A graphon with values in `{0,1}` is given by a symmetric measurable function. `cographonRel` is
  defined without proofs; `cographonRel_symm_measurable` says that it is symmetric and Borel.

**Conventions.** "With probability tending to one" means that the (outer) probability of the
complement tends to `0`. One infinite sample serves all `n`. Measurability of the data (almost
everywhere for `s` and `U`) is a hypothesis. For every `p` the hypotheses can be satisfied: the
library behind `Solution.lean` proves it in `exists_brownianSeparablePermuton_setup` and
`exists_brownianCographon_setup`. Short proofs inside definitions, such as continuity, are complete.
-/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-! ### The signed excursion -/

/-- The path `t ↦ W_t - t W_1` on `[0,1]`: the Brownian bridge, if `W` is a Brownian motion. -/
def bridgePath {Ω : Type*} (W : NNReal → Ω → ℝ) (hW : ∀ ω, Continuous fun t => W t ω) (ω : Ω) :
    C(I, ℝ) :=
  ⟨fun t => W (t : ℝ).toNNReal ω - (t : ℝ) * W 1 ω, by
    have h : Continuous fun t : I => W (t : ℝ).toNNReal ω :=
      (hW ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)
    fun_prop⟩

/-- The first time at which the continuous path `f` attains its minimum over `[0,1]`. (The set of
minimizers is closed and nonempty, so it contains its infimum.) -/
noncomputable def firstArgmin (f : C(I, ℝ)) : I :=
  sInf {s : I | ∀ u : I, f s ≤ f u}

/-- The Vervaat transform `t ↦ f(τ + t mod 1) - f(τ)` of `f`, where `τ` is its first minimizer. -/
noncomputable def vervaat (f : C(I, ℝ)) : I → ℝ :=
  fun t => f (Set.projIcc 0 1 zero_le_one (Int.fract ((firstArgmin f : ℝ) + t))) -
    f (firstArgmin f)

/-- `e` is a normalized Brownian excursion under the probability measure `P`: as a random function
on `[0,1]`, it has the law of the Vervaat transform of a Brownian bridge. This is Vervaat's theorem
(Ann. Probab. 7, 1979), used here as the definition. `IsBrownianReal`: Mathlib's Brownian motion. -/
def IsBrownianExcursion {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (P : Measure Ω) :
    Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : NNReal → Ω' → ℝ)
    (hW : ∀ ω', Continuous fun t => W t ω'),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧ ProbabilityTheory.IsBrownianReal W P' ∧
    AEMeasurable (fun ω => ⇑(e ω)) P ∧
    AEMeasurable (fun ω' => vervaat (bridgePath W hW ω')) P' ∧
    P.map (fun ω => ⇑(e ω)) = P'.map (fun ω' => vervaat (bridgePath W hW ω'))

/-- The two signs `⊕` and `⊖`. -/
inductive Sign | plus | minus

/-- Every set of signs is measurable. -/
instance instMeasurableSpaceSign : MeasurableSpace Sign := ⊤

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

/-- An enumeration of all pairs of rationals; pair number `j` stands for a rational interval. -/
def ratInterval (j : ℕ) : ℚ × ℚ := Denumerable.ofNat (ℚ × ℚ) j

/-- `m` lies strictly between `a` and `b` and is the unique minimizer of `f` on `[a,b] ∩ [0,1]`. -/
def IsUniqueMinOn (f : I → ℝ) (a b : ℝ) (m : I) : Prop :=
  a < m ∧ (m : ℝ) < b ∧ ∀ u : I, a ≤ u → (u : ℝ) ≤ b → u ≠ m → f m < f u

/-- The strict local minimum `m` of `f` has sign `sg`. The signs are indexed by the local minima:
`m` receives `s j` for the first `j` such that `m` lies inside rational interval number `j` and is
the unique minimizer of `f` there. Different minima have different indices `j`. -/
def MinSign (f : I → ℝ) (s : ℕ → Sign) (m : I) (sg : Sign) : Prop :=
  ∃ j : ℕ, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧
    (∀ i < j, ¬ IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2 m) ∧ s j = sg

/-- `x < y`, the minimum of `f` on `[x,y]` is attained at a unique point `ℓ_{x,y}`, this point lies
in `(x,y)`, and it has sign `sg`. -/
def MinBetween (f : I → ℝ) (s : ℕ → Sign) (x y : I) (sg : Sign) : Prop :=
  x < y ∧ ∃ m : I, x < m ∧ m < y ∧ (∀ u : I, x ≤ u → u ≤ y → u ≠ m → f m < f u) ∧
    MinSign f s m sg

/-! ### The Brownian separable permuton and its permutations -/

/-- The relation `x ◁ y` of (1.1): for `x < y`, `x ◁ y` if `ℓ_{x,y}` has sign `⊕`, and `y ◁ x` if it
has sign `⊖`. -/
def ExcPrec (f : I → ℝ) (s : ℕ → Sign) (x y : I) : Prop :=
  MinBetween f s x y Sign.plus ∨ MinBetween f s y x Sign.minus

/-- The function `ψ(t) = Leb {x ∈ [0,1] : x ◁ t}` of (1.2). The proofs show `0 ≤ ψ(t) ≤ 1`. -/
noncomputable def excPsi (f : I → ℝ) (s : ℕ → Sign) (t : I) : I :=
  ⟨(volume {x : I | ExcPrec f s x t}).toReal, ENNReal.toReal_nonneg, by
    have h : volume {x : I | ExcPrec f s x t} ≤ 1 := prob_le_one
    calc (volume {x : I | ExcPrec f s x t}).toReal ≤ (1 : ENNReal).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top h
      _ = 1 := ENNReal.toReal_one⟩

/-- The image of Lebesgue measure on `[0,1]` under `t ↦ (t, ψ(t))`, as in (1.3). For a signed
excursion this is the Brownian separable permuton `μ_p`. -/
noncomputable def sepPermuton (f : I → ℝ) (s : ℕ → Sign) : Measure (I × I) :=
  (volume : Measure I).map fun t => (t, excPsi f s t)

/-- For measurable `M` and `Z i`: conditionally on the random probability measure `M`, the points
`Z 0, Z 1, …` are i.i.d. with law `M`. That is, for all `n` and all Borel sets `A`, `B`,
`P(M ∈ B, (Z 0, …, Z (n-1)) ∈ A) = E[1_{M ∈ B} M^{⊗n}(A)]`. Probability measures carry the Borel
σ-algebra of the weak topology. -/
def IsCondIIDSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I) : Prop :=
  ∀ (n : ℕ) (A : Set (Fin n → I × I)), MeasurableSet A →
    ∀ B : Set (ProbabilityMeasure (I × I)), MeasurableSet[borel _] B →
      P {ω | M ω ∈ B ∧ (fun i : Fin n => Z i ω) ∈ A} =
        ∫⁻ ω in M ⁻¹' B, Measure.pi (fun _ : Fin n => ((M ω : Measure (I × I)))) A ∂P

/-- The permutation induced by `n` points (§1.1), counting from `0`: `σ(i) = j` if the point with
`i`-th lowest `x`-coordinate has `j`-th lowest `y`-coordinate. Ties are broken by the index of the
point; for `μ_p` they have probability zero. -/
noncomputable def inducedPerm {n : ℕ} (z : Fin n → I × I) : Equiv.Perm (Fin n) :=
  (Tuple.sort fun i => (z i).1).trans (Tuple.sort fun i => (z i).2).symm

/-- `LIS(π)`: the largest size of a set of indices on which the permutation `π` is increasing. -/
def permLIS {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j).sup
    Finset.card

/-! ### The Brownian cographon and its graphs -/

/-- `t` is a regular point of `f` (§2.1): arbitrarily close to `t`, on both sides, `f` takes values
below `f t`. -/
def IsRegularPoint (f : I → ℝ) (t : I) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ t₁ : I, (t : ℝ) - ε < t₁ ∧ t₁ < t ∧ f t₁ < f t) ∧
      (∃ t₂ : I, t < t₂ ∧ (t₂ : ℝ) < t + ε ∧ f t₂ < f t)

/-- The Brownian cographon (1.6), as the relation `W_p(x,y) = 1`: a representative of the graphon,
which the paper defines up to relabeling. The relation fails exactly if `x` and `y` are regular and
the minimum between them has sign `⊖`. So the value is `1` if `x` or `y` is not regular, as in the
paper, and also if no sign is defined, for instance if `x = y`. -/
def cographonRel (f : C(I, ℝ)) (s : ℕ → Sign) (x y : I) : Prop :=
  ¬ (IsRegularPoint f x ∧ IsRegularPoint f y ∧
      (MinBetween f s x y Sign.minus ∨ MinBetween f s y x Sign.minus))

/-- **Supporting statement.** For every continuous `f` and all signs `s`, `cographonRel f s` is
symmetric and its edge set is Borel. So it is a graphon with values in `{0,1}`. -/
theorem cographonRel_symm_measurable (f : C(I, ℝ)) (s : ℕ → Sign) :
    (∀ x y, cographonRel f s x y → cographonRel f s y x) ∧
      MeasurableSet {q : I × I | cographonRel f s q.1 q.2} := by
  sorry

/-- The graph on `{0, …, n-1}` sampled from the Brownian cographon at the points `u` (§1.2):
distinct `i` and `j` are adjacent if and only if `W_p(u i, u j) = 1`. -/
def cographonGraph {n : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign) (u : Fin n → I) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ cographonRel f s (u i) (u j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ⟨h'.2.1, h'.1, h'.2.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `LHS(G)`: the largest size of a homogeneous set (a clique or an independent set) of `G`. -/
noncomputable def homogeneousNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {k | ∃ t : Finset (Fin n), G.IsNClique k t ∨ G.IsNIndepSet k t}

/-! ### The exponents of Remark 1.2 -/

/-- `Φ^S(q) = ∫_0^∞ (1 - e^{-qx}) (1_{x ≤ log 2} + p 1_{x > log 2}) 2eˣ / √(2π(eˣ - 1)³) dx`, used
for `q > -1/2`, where the integral converges. -/
noncomputable def laplaceS (p q : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) * (if x ≤ Real.log 2 then 1 else p) *
    (2 * Real.exp x / √(2 * Real.pi * (Real.exp x - 1) ^ 3))

/-- `λ_*(p)` for `0 < p < 1`: the solution `l ∈ (0, 1/2)` of `Φ^S(-l) = -2(1-p)√(2/π)`. -/
noncomputable def lowerRoot (p : ℝ) : ℝ :=
  sInf {l ∈ Set.Ioo (0 : ℝ) (1 / 2) | laplaceS p (-l) = -(2 * (1 - p) * √(2 / Real.pi))}

/-- **Supporting statement.** For `0 < p < 1`, the equation for `λ_*(p)` has exactly one solution in
`(0, 1/2)`, and it is `lowerRoot p`. -/
theorem lowerRoot_spec (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    {l ∈ Set.Ioo (0 : ℝ) (1 / 2) | laplaceS p (-l) = -(2 * (1 - p) * √(2 / Real.pi))} =
      {lowerRoot p} := by
  sorry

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

/-- **Supporting statement.** For `0 < p < 1`, `γ < 0` and `1/2 < r < 1`, equation (1.5) has exactly
one solution in `(0, 1/2)`, and it is `kappaRoot p γ r`. -/
theorem kappaRoot_spec (p γ r : ℝ) (hp : p ∈ Set.Ioo 0 1) (hγ : γ < 0)
    (hr : r ∈ Set.Ioo (1 / 2) 1) :
    {k ∈ Set.Ioo (0 : ℝ) (1 / 2) | kappaEquation p γ r k = 0} = {kappaRoot p γ r} := by
  sorry

/-- The upper exponent `β^*(p) = 1 - λ^*(p)`, where `λ^*(p)` is the supremum over `0 < β < log 2`
and `δ > 0` of `min {βδ, sup_{γ < 0} (γδ + κ^*_{γ,r}(p))}` with `r = e^{-β} ∈ (1/2, 1)`. All suprema
are over nonempty sets bounded above by `1/2`, since `γδ < 0` and `κ^* < 1/2`. -/
noncomputable def upperExponent (p : ℝ) : ℝ :=
  1 - ⨆ (β : Set.Ioo 0 (Real.log 2)) (δ : Set.Ioi (0 : ℝ)),
    min ((β : ℝ) * δ) (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaRoot p γ (Real.exp (-β)))

/-! ### Main results -/

/-- **Theorem 1.1.** Let `0 < p < 1`, let `(e, s)` be a signed excursion with parameter `p`, let the
random measure `M` be almost surely the Brownian separable permuton built from it, and let `Z 0`,
`Z 1`, … be i.i.d. with law `M` conditionally on `M`. Then `1/2 < α_*(p) ≤ β^*(p) < 1`. For each
`α < α_*(p)` and `β > β^*(p)`, the permutation `σ_n` induced by `Z 0, …, Z (n-1)` satisfies
`n^α ≤ LIS(σ_n) ≤ n^β` with probability tending to one as `n → ∞`. -/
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
  sorry

/-- **Theorem 1.3.** Let `0 < p < 1`, let `(e, s)` be a signed excursion with parameter `p`, and let
`U 0, U 1, …` be i.i.d. uniform points independent of `(e, s)`. Let `G_n` be the graph sampled from
the Brownian cographon at `U 0, …, U (n-1)`. For each `α < α_*(p)` and `β > β^*(p)`, the clique
number of `G_n` is between `n^α` and `n^β` with probability tending to one as `n → ∞`. For each
`α < α_*(1-p)` and `β > β^*(1-p)`, the same holds for the independence number of `G_n`. -/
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
  sorry

/-- **Corollary 1.4.** In the setting of Theorem 1.3, let `q = max p (1-p)`. For each `α < α_*(q)`
and `β > β^*(q)`, the largest homogeneous set of `G_n` has size between `n^α` and `n^β` with
probability tending to one as `n → ∞`. -/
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
  sorry

end LISPowerLaw
