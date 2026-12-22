module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSided
public import LISPowerLaw.Proofs.LawTransfer.ExcursionLaw

/-! Finite-dimensional laws and preterminal density for Brownian bridge prefixes. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

open LISPowerLaw

/-- The linear change from unit time to the interval `[0,s]`. -/
noncomputable def preterminalTimeMap (s : ℝ≥0) (hs : s ≤ 1) : C(I, I) := by
  have hsR : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have htime : Continuous (fun u : I => (s : ℝ) * (u : ℝ)) :=
    continuous_const.mul continuous_subtypeVal
  refine ⟨fun u => ⟨(s : ℝ) * (u : ℝ), ?_⟩, ?_⟩
  · exact ⟨mul_nonneg (NNReal.coe_nonneg s) u.2.1,
      (mul_le_mul_of_nonneg_left u.2.2 (NNReal.coe_nonneg s)).trans (by simpa using hsR)⟩
  · exact htime.subtype_mk (fun u =>
      ⟨mul_nonneg (NNReal.coe_nonneg s) u.2.1,
        (mul_le_mul_of_nonneg_left u.2.2 (NNReal.coe_nonneg s)).trans (by simpa using hsR)⟩)

/-- The corresponding time in `ℝ≥0`, for evaluating Brownian motion. -/
noncomputable def preterminalTimeNN (s : ℝ≥0) (u : I) : ℝ≥0 :=
  Real.toNNReal ((s : ℝ) * (u : ℝ))

theorem continuous_preterminalTimeNN (s : ℝ≥0) : Continuous (preterminalTimeNN s) := by
  exact continuous_real_toNNReal.comp (continuous_const.mul continuous_subtypeVal)

/-- Brownian motion stopped at the deterministic time `s`, parametrized on `I`. -/
noncomputable def preterminalBrownianPath {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : ℝ≥0) (_hs : s ≤ 1) (ω : Ω) : C(I, ℝ) :=
  ⟨fun u => W (preterminalTimeNN s u) ω,
    (hcont ω).comp (continuous_preterminalTimeNN s)⟩
/-- Brownian motion's fluctuation after removing its linear interpolation to a later endpoint has
zero covariance with that endpoint. -/
theorem covariance_brownian_bridgeResidual_endpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P)
    {t s : ℝ≥0} (hs : 0 < s) (hts : t ≤ s) :
    cov[fun ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω, fun ω => W s ω; P] = 0 := by
  let c : ℝ := (t : ℝ) / (s : ℝ)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hGP := hW.toIsPreBrownianReal.isGaussianProcess
  have hmemT : MemLp (W t) 2 P := (hGP.hasGaussianLaw_eval t).memLp_two
  have hmemS : MemLp (W s) 2 P := (hGP.hasGaussianLaw_eval s).memLp_two
  have hmemc : MemLp (fun ω => c * W s ω) 2 P := hmemS.const_mul c
  change cov[(W t) - (fun ω => c * W s ω), W s; P] = 0
  rw [covariance_sub_left hmemT hmemc hmemS, covariance_const_mul_left,
    hW.toIsPreBrownianReal.covariance_eval, hW.toIsPreBrownianReal.covariance_eval]
  simp only [min_eq_left hts, min_self]
  dsimp [c]
  field_simp [hsR.ne']
  ring
/-- The full finite-prefix Brownian bridge residual process is independent of its endpoint. -/
theorem indepFun_brownian_bridgeResidualProcess_endpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {s : ℝ≥0} (hs : 0 < s) :
    IndepFun
      (fun ω (t : Set.Iic s) => W t ω - (t : ℝ) / (s : ℝ) * W s ω)
      (fun ω (_ : Unit) => W s ω) P := by
  let R : Set.Iic s → Ω → ℝ := fun t ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω
  let Z : (Set.Iic s ⊕ Unit) → Ω → ℝ := Sum.elim R (fun _ ω => W s ω)
  have hGP := hW.toIsPreBrownianReal.isGaussianProcess
  have hZ : IsGaussianProcess Z P := hGP.of_isGaussianProcess fun j => by
    cases j with
    | inl t =>
      let K : Finset ℝ≥0 := insert (t : ℝ≥0) {s}
      let pt : K := ⟨t, by simp [K]⟩
      let ps : K := ⟨s, by simp [K]⟩
      let c : ℝ := (t : ℝ) / (s : ℝ)
      let L : (K → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj pt - c • ContinuousLinearMap.proj ps
      refine ⟨K, L, ?_⟩
      intro ω
      simp [Z, R, L, c, K, pt, ps, Finset.restrict]
    | inr _ =>
      let K : Finset ℝ≥0 := {s}
      let ps : K := ⟨s, by simp [K]⟩
      let L : (K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ps
      refine ⟨K, L, ?_⟩
      intro ω
      simp [Z, L, K, ps, Finset.restrict]
  apply hZ.indepFun_of_covariance_eq_zero
  · intro t
    exact ((hW.toIsPreBrownianReal.aemeasurable t).sub
      ((hW.toIsPreBrownianReal.aemeasurable s).const_mul _))
  · intro _
    exact hW.toIsPreBrownianReal.aemeasurable s
  · intro t _
    simpa [R] using
      covariance_brownian_bridgeResidual_endpoint hW hs t.2

/-- A finite set of Brownian bridge residual coordinates is independent of the Brownian endpoint;
their joint law is the product of the residual law and the endpoint Gaussian law. -/
theorem brownian_bridgeResidual_prefix_endpoint_joint_law {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {s : ℝ≥0} (hs : 0 < s)
    (J : Finset (Set.Iic s)) :
    P.map (fun ω => (J.restrict (fun t =>
      W t ω - (t : ℝ) / (s : ℝ) * W s ω), W s ω)) =
      (P.map fun ω => J.restrict (fun t =>
        W t ω - (t : ℝ) / (s : ℝ) * W s ω)).prod
        (ProbabilityTheory.gaussianReal 0 s) := by
  let R : Set.Iic s → Ω → ℝ := fun t ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω
  let p : (Set.Iic s → ℝ) → (↑J → ℝ) := fun g => J.restrict g
  let e : (Unit → ℝ) → ℝ := fun g => g ()
  have hp : Measurable p := by
    apply measurable_pi_iff.mpr
    intro t
    exact measurable_pi_apply (t : Set.Iic s)
  have he : Measurable e := measurable_pi_apply ()
  have hR : AEMeasurable (fun ω => J.restrict (R · ω)) P := by
    apply aemeasurable_pi_iff.mpr
    intro t
    exact ((hW.toIsPreBrownianReal.aemeasurable t).sub
      ((hW.toIsPreBrownianReal.aemeasurable s).const_mul _))
  have hS : AEMeasurable (W s) P := hW.toIsPreBrownianReal.aemeasurable s
  have hIndep := indepFun_brownian_bridgeResidualProcess_endpoint hW hs
  have hcomp := hIndep.comp hp he
  calc
    P.map (fun ω => (J.restrict (R · ω), W s ω)) =
        (P.map fun ω => J.restrict (R · ω)).prod (P.map (W s)) :=
      hcomp.map_prod_eq_prod_map_map hR hS
    _ = (P.map fun ω => J.restrict (R · ω)).prod
        (ProbabilityTheory.gaussianReal 0 s) := by
      rw [(hW.toIsPreBrownianReal.hasLaw_eval s).map_eq]

/-- The variance of the common scalar factor in a Brownian bridge prefix. -/
theorem brownian_bridgeResidual_variance {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) :
    NNReal.mk (((1 - (s : ℝ)) / (s : ℝ)) ^ 2)
      (sq_nonneg ((1 - (s : ℝ)) / (s : ℝ))) * s + (1 - s) = (1 - s) / s := by
  apply NNReal.coe_injective
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have huR : ((1 - s : ℝ≥0) : ℝ) = 1 - (s : ℝ) := NNReal.coe_sub hs1.le
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, huR]
  change (((1 - (s : ℝ)) / (s : ℝ)) ^ 2) * (s : ℝ) +
      (1 - (s : ℝ)) = (1 - (s : ℝ)) / (s : ℝ)
  field_simp [hsR.ne']
  ring

/-- Sums of independent centered Gaussian variables remain centered Gaussian, with variances added. -/
theorem hasLaw_add_independent_gaussians {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {v w : ℝ≥0} (hXY : IndepFun X Y P)
    (hX : HasLaw X (ProbabilityTheory.gaussianReal 0 v) P)
    (hY : HasLaw Y (ProbabilityTheory.gaussianReal 0 w) P) :
    HasLaw (fun ω => X ω + Y ω) (ProbabilityTheory.gaussianReal 0 (v + w)) P := by
  have hmap : P.map (fun ω => X ω + Y ω) =
      ProbabilityTheory.gaussianReal 0 (v + w) := by
    calc
      P.map (fun ω => X ω + Y ω) = P.map X ∗ P.map Y :=
        hXY.map_add_eq_map_conv_map₀' hX.aemeasurable hY.aemeasurable
          (by rw [hX.map_eq]; exact IsFiniteMeasure.toSigmaFinite _)
          (by rw [hY.map_eq]; exact IsFiniteMeasure.toSigmaFinite _)
      _ = ProbabilityTheory.gaussianReal 0 v ∗ ProbabilityTheory.gaussianReal 0 w := by
        rw [hX.map_eq, hY.map_eq]
      _ = ProbabilityTheory.gaussianReal 0 (v + w) := by
        rw [ProbabilityTheory.gaussianReal_conv_gaussianReal]
        congr 1
        ring
  exact ⟨hX.aemeasurable.add hY.aemeasurable, hmap⟩

/-- A scaled Brownian endpoint is independent of the subsequent increment. -/
theorem indepFun_scaledBrownian_endpoint_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (s u : ℝ≥0) (c : ℝ) :
    IndepFun (fun ω => c * W s ω) (fun ω => -(W (s + u) ω - W s ω)) P := by
  have hIndep := indepFun_brownian_increment_past_time hW s u
  let endpoint : Set.Iic s := ⟨s, le_rfl⟩
  have hscaleMeas : Measurable (fun f : Set.Iic s → ℝ => c * f endpoint) :=
    measurable_const.mul (measurable_pi_apply endpoint)
  exact hIndep.symm.comp hscaleMeas measurable_neg

/-- A scaled Brownian endpoint has the corresponding scaled Gaussian law. -/
theorem hasLaw_scaledBrownian_endpoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (s : ℝ≥0) (c : ℝ) :
    HasLaw (fun ω => c * W s ω)
      (ProbabilityTheory.gaussianReal 0 ((NNReal.mk (c ^ 2) (sq_nonneg c)) * s)) P := by
  simpa only [mul_zero] using
    ProbabilityTheory.gaussianReal_const_mul (hW.toIsPreBrownianReal.hasLaw_eval s) c

/-- The negative Brownian increment over an interval is centered Gaussian with variance the
interval length. -/
theorem hasLaw_negBrownian_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (s u : ℝ≥0) :
    HasLaw (fun ω => -(W (s + u) ω - W s ω))
      (ProbabilityTheory.gaussianReal 0 u) P := by
  have hE := hasLaw_brownian_increment_time hW s u
  change HasLaw (-(fun ω => W (s + u) ω - W s ω))
    (ProbabilityTheory.gaussianReal 0 u) P
  rw [Pi.neg_def, ← Function.comp_def]
  have hNegLaw : HasLaw (fun x : ℝ => -x)
      (ProbabilityTheory.gaussianReal 0 u) (ProbabilityTheory.gaussianReal 0 u) := by
    refine ⟨by fun_prop, ?_⟩
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := u)
  exact HasLaw.comp hNegLaw hE

/-- The common scalar factor in a Brownian bridge prefix has variance `(1-s)/s`. -/
theorem hasLaw_brownian_bridgeResidual_scalar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) :
    HasLaw
      (fun ω => ((1 - (s : ℝ)) / (s : ℝ)) * W s ω - (W 1 ω - W s ω))
      (ProbabilityTheory.gaussianReal 0 ((1 - s) / s)) P := by
  let u : ℝ≥0 := 1 - s
  let c : ℝ := (1 - (s : ℝ)) / (s : ℝ)
  let v : ℝ≥0 := NNReal.mk (c ^ 2) (sq_nonneg c) * s
  have hsu : s + u = 1 := by
    dsimp [u]
    exact add_tsub_cancel_of_le hs1.le
  have hScaledIndep := indepFun_scaledBrownian_endpoint_increment hW s u c
  have hScaled : HasLaw (fun ω => c * W s ω)
      (ProbabilityTheory.gaussianReal 0 v) P := by
    exact hasLaw_scaledBrownian_endpoint hW s c
  have hNeg : HasLaw (fun ω => -(W (s + u) ω - W s ω))
      (ProbabilityTheory.gaussianReal 0 u) P :=
    hasLaw_negBrownian_increment hW s u
  have hsum := hasLaw_add_independent_gaussians hScaledIndep hScaled hNeg
  have hvar : v + u = (1 - s) / s := by
    simpa [v, u, c] using brownian_bridgeResidual_variance hs hs1
  have hsum' : HasLaw (fun ω => c * W s ω - (W (s + u) ω - W s ω))
      (ProbabilityTheory.gaussianReal 0 ((1 - s) / s)) P := by
    convert hsum using 1
    rw [hvar]
  have hfun : (fun ω => c * W s ω - (W (s + u) ω - W s ω)) =
      (fun ω => ((1 - (s : ℝ)) / (s : ℝ)) * W s ω - (W 1 ω - W s ω)) := by
    funext ω
    rw [hsu]
  rw [← hfun]
  exact hsum'

/-- A preterminal bridge residual is uncorrelated with the scalar endpoint factor used to extend
the bridge past the deterministic cut time. -/
theorem covariance_brownian_bridgeResidual_commonScalar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1)
    {t : ℝ≥0} (hts : t ≤ s) :
    cov[fun ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω,
      fun ω => ((1 - (s : ℝ)) / (s : ℝ)) * W s ω - (W 1 ω - W s ω); P] = 0 := by
  let a : ℝ := (t : ℝ) / (s : ℝ)
  let c : ℝ := (1 - (s : ℝ)) / (s : ℝ)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1R : (s : ℝ) < 1 := by exact_mod_cast hs1
  have ht1 : t ≤ 1 := le_trans hts (by exact_mod_cast hs1.le)
  have hGP := hW.toIsPreBrownianReal.isGaussianProcess
  have hmemT : MemLp (W t) 2 P := (hGP.hasGaussianLaw_eval t).memLp_two
  have hmemS : MemLp (W s) 2 P := (hGP.hasGaussianLaw_eval s).memLp_two
  have hmem1 : MemLp (W 1) 2 P := (hGP.hasGaussianLaw_eval 1).memLp_two
  have hmemA : MemLp (fun ω => a * W s ω) 2 P := hmemS.const_mul a
  have hmemC : MemLp (fun ω => c * W s ω) 2 P := hmemS.const_mul c
  have hmemE : MemLp (fun ω => W 1 ω - W s ω) 2 P := hmem1.sub hmemS
  have hResidualE : cov[(W t) - (fun ω => a * W s ω),
      (W 1) - (W s); P] = 0 := by
    rw [covariance_sub_sub hmemT hmemA hmem1 hmemS]
    simp [a, hW.toIsPreBrownianReal.covariance_eval, min_eq_left hts,
      min_eq_left ht1, min_eq_left hs1R.le, min_self, covariance_const_mul_left]
  have hResidualS : cov[(W t) - (fun ω => a * W s ω), W s; P] = 0 := by
    exact covariance_brownian_bridgeResidual_endpoint hW hs hts
  change cov[(W t) - (fun ω => a * W s ω),
    (fun ω => c * W s ω) - (fun ω => W 1 ω - W s ω); P] = 0
  rw [covariance_sub_right (hmemT.sub hmemA) hmemC hmemE,
    covariance_const_mul_right]
  change c * cov[(W t) - (fun ω => a * W s ω), W s; P] -
      cov[(W t) - (fun ω => a * W s ω), (W 1) - (W s); P] = 0
  rw [hResidualS, hResidualE]
  simp

/-- The entire Brownian bridge residual process before time `s` is independent of its common
Gaussian extension coefficient. -/
theorem indepFun_brownian_bridgeResidualProcess_commonScalar {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {s : ℝ≥0}
    (hs : 0 < s) (hs1 : s < 1) :
    IndepFun
      (fun ω (t : Set.Iic s) => W t ω - (t : ℝ) / (s : ℝ) * W s ω)
      (fun ω (_ : Unit) => ((1 - (s : ℝ)) / (s : ℝ)) * W s ω -
        (W 1 ω - W s ω)) P := by
  let R : Set.Iic s → Ω → ℝ := fun t ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω
  let c : ℝ := (1 - (s : ℝ)) / (s : ℝ)
  let Q : Ω → ℝ := fun ω => c * W s ω - (W 1 ω - W s ω)
  let Z : (Set.Iic s ⊕ Unit) → Ω → ℝ := Sum.elim R (fun _ ω => Q ω)
  have hGP := hW.toIsPreBrownianReal.isGaussianProcess
  have hZ : IsGaussianProcess Z P := hGP.of_isGaussianProcess fun j => by
    cases j with
    | inl t =>
      let K : Finset ℝ≥0 := insert (t : ℝ≥0) {s}
      let pt : K := ⟨t, by simp [K]⟩
      let ps : K := ⟨s, by simp [K]⟩
      let a : ℝ := (t : ℝ) / (s : ℝ)
      let L : (K → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj pt - a • ContinuousLinearMap.proj ps
      refine ⟨K, L, ?_⟩
      intro ω
      simp [Z, R, L, a, K, pt, ps, Finset.restrict]
    | inr _ =>
      let K : Finset ℝ≥0 := insert s {1}
      let ps : K := ⟨s, by simp [K]⟩
      let p1 : K := ⟨1, by simp [K]⟩
      let L : (K → ℝ) →L[ℝ] ℝ :=
        ((c + 1) • ContinuousLinearMap.proj ps) - ContinuousLinearMap.proj p1
      refine ⟨K, L, ?_⟩
      intro ω
      simp [Z, Q, L, K, ps, p1, Finset.restrict]
      ring
  apply hZ.indepFun_of_covariance_eq_zero
  · intro t
    exact (hW.toIsPreBrownianReal.aemeasurable t).sub
      ((hW.toIsPreBrownianReal.aemeasurable s).const_mul _)
  · intro _
    exact ((hW.toIsPreBrownianReal.aemeasurable s).const_mul c).sub
      ((hW.toIsPreBrownianReal.aemeasurable 1).sub
        (hW.toIsPreBrownianReal.aemeasurable s))
  · intro t _
    simpa [R, Q, c] using
      covariance_brownian_bridgeResidual_commonScalar hW hs hs1 t.2
/-- Scaling the common residual coefficient by `s` gives the bridge endpoint variance. -/
theorem brownian_bridgeResidual_endpoint_variance {s : ℝ≥0}
    (hs : 0 < s) :
    (NNReal.mk ((s : ℝ) ^ 2) (sq_nonneg (s : ℝ)) * ((1 - s) / s)) =
      s * (1 - s) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hmk : NNReal.mk ((s : ℝ) ^ 2) (sq_nonneg (s : ℝ)) = s * s := by
    apply NNReal.coe_injective
    change (s : ℝ) ^ 2 = (s : ℝ) * (s : ℝ)
    ring
  rw [hmk]
  field_simp [ne_of_gt hs]

/-- A finite bridge-residual prefix and the bridge endpoint have a product law. -/
theorem brownian_bridgeResidual_prefix_bridgeEndpoint_joint_law {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {s : ℝ≥0}
    (hs : 0 < s) (hs1 : s < 1) (J : Finset (Set.Iic s)) :
    P.map (fun ω => (J.restrict (fun t =>
      W t ω - (t : ℝ) / (s : ℝ) * W s ω),
      W s ω - (s : ℝ) * W 1 ω)) =
      (P.map fun ω => J.restrict (fun t =>
        W t ω - (t : ℝ) / (s : ℝ) * W s ω)).prod
        (ProbabilityTheory.gaussianReal 0 (s * (1 - s))) := by
  let R : Set.Iic s → Ω → ℝ := fun t ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω
  let Q : Ω → ℝ := fun ω => ((1 - (s : ℝ)) / (s : ℝ)) * W s ω -
    (W 1 ω - W s ω)
  let p : (Set.Iic s → ℝ) → (↑J → ℝ) := fun g => J.restrict g
  let q : (Unit → ℝ) → ℝ := fun g => (s : ℝ) * g ()
  have hp : Measurable p := by
    apply measurable_pi_iff.mpr
    intro t
    exact measurable_pi_apply (t : Set.Iic s)
  have hq : Measurable q := measurable_const.mul (measurable_pi_apply ())
  have hR : AEMeasurable (fun ω => J.restrict (R · ω)) P := by
    apply aemeasurable_pi_iff.mpr
    intro t
    exact ((hW.toIsPreBrownianReal.aemeasurable t).sub
      ((hW.toIsPreBrownianReal.aemeasurable s).const_mul _))
  have hQ : HasLaw Q (ProbabilityTheory.gaussianReal 0 ((1 - s) / s)) P := by
    simpa [Q] using hasLaw_brownian_bridgeResidual_scalar hW hs hs1
  have hsq : HasLaw (fun ω => (s : ℝ) * Q ω)
      (ProbabilityTheory.gaussianReal 0 (s * (1 - s))) P := by
    have hscaled := ProbabilityTheory.gaussianReal_const_mul hQ (s : ℝ)
    rw [brownian_bridgeResidual_endpoint_variance hs] at hscaled
    simpa only [mul_zero] using hscaled
  have hIndep := indepFun_brownian_bridgeResidualProcess_commonScalar hW hs hs1
  have hcomp := hIndep.comp hp hq
  have hsqAEM : AEMeasurable (fun ω => (s : ℝ) * Q ω) P :=
    hQ.aemeasurable.const_mul _
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hendpoint : ∀ ω, W s ω - (s : ℝ) * W 1 ω = (s : ℝ) * Q ω := by
    intro ω
    dsimp [Q]
    field_simp [hsR.ne']
    ring
  have hmapcongr : P.map (fun ω =>
      (J.restrict (R · ω), W s ω - (s : ℝ) * W 1 ω)) =
      P.map (fun ω => (J.restrict (R · ω), (s : ℝ) * Q ω)) := by
    apply Measure.map_congr
    filter_upwards with ω
    apply Prod.ext
    · rfl
    · exact hendpoint ω
  calc
    P.map (fun ω => (J.restrict (R · ω), W s ω - (s : ℝ) * W 1 ω)) =
        P.map (fun ω => (J.restrict (R · ω), (s : ℝ) * Q ω)) := hmapcongr
    _ =
        (P.map fun ω => J.restrict (R · ω)).prod
          (ProbabilityTheory.gaussianReal 0 (s * (1 - s))) := by
      rw [hcomp.map_prod_eq_prod_map_map hR hsqAEM, hsq.map_eq]

/-- Pushing a measure weighted by a target function composed with a measurable map is the same as
weighting the pushforward measure. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (F : α → β) (hF : Measurable F)
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity (g ∘ F)).map F = (μ.map F).withDensity g := by
  ext s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hs.preimage hF), withDensity_apply _ hs]
  rw [← lintegral_indicator hs]
  rw [lintegral_map' (hg.indicator hs).aemeasurable hF.aemeasurable]
  have hindicator : (fun a => s.indicator g (F a)) =
      (F ⁻¹' s).indicator (g ∘ F) := by
    funext a
    by_cases ha : F a ∈ s <;> simp [ha]
  rw [hindicator]
  exact (lintegral_indicator (hs.preimage hF) (g ∘ F)).symm
end LISPowerLaw.Proofs.BridgeDecomp

end
