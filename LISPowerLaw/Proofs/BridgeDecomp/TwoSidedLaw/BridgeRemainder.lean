module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TimeReversal

/-! The bridge covariance split at a deterministic intermediate time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- A bridge coordinate before `s` is uncorrelated with the bridge remainder after `s`, after
subtracting the linear interpolation from the value at `s`. -/
theorem covariance_bridgePath_preterminal_postterminal_residual
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {a s c : I}
    (has : a ≤ s) (hsc : s ≤ c) (hs1 : (s : ℝ) < 1) :
    cov[(fun ω => bridgePath W hcont ω a),
      (fun ω => bridgePath W hcont ω c -
        ((1 - (c : ℝ)) / (1 - (s : ℝ))) * bridgePath W hcont ω s); P] = 0 := by
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let q : ℝ := (1 - (c : ℝ)) / (1 - (s : ℝ))
  have hG : IsGaussianProcess B P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hmem (t : I) : MemLp (B t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  have hasR : (a : ℝ) ≤ (s : ℝ) := has
  have hscR : (s : ℝ) ≤ (c : ℝ) := hsc
  have hden : 1 - (s : ℝ) ≠ 0 := ne_of_gt (by linarith)
  change cov[B a, B c - (fun ω => q * B s ω); P] = 0
  rw [covariance_sub_right (hmem a) (hmem c) ((hmem s).const_mul q),
    covariance_const_mul_right,
    LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont a c,
    LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont a s]
  rw [min_eq_left (hasR.trans hscR), min_eq_left hasR]
  dsimp [q]
  field_simp [hden]
  ring

/-- After removing the linear endpoint interpolation, the bridge remainder has the covariance of
a Brownian bridge scaled by the residual interval length. -/
theorem covariance_bridgePath_postterminal_residual
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s t u : I)
    (hs1 : (s : ℝ) < 1) :
    cov[(fun ω => bridgePath W hcont ω
          ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
            constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩ -
        (1 - (t : ℝ)) * bridgePath W hcont ω s),
      (fun ω => bridgePath W hcont ω
          ⟨(s : ℝ) + (1 - (s : ℝ)) * (u : ℝ), by
            constructor <;> nlinarith [s.2.1, s.2.2, u.2.1, u.2.2, hs1]⟩ -
        (1 - (u : ℝ)) * bridgePath W hcont ω s); P] =
      (1 - (s : ℝ)) * (min (t : ℝ) (u : ℝ) - (t : ℝ) * (u : ℝ)) := by
  let φ (v : I) : I :=
    ⟨(s : ℝ) + (1 - (s : ℝ)) * (v : ℝ), by
      constructor <;> nlinarith [s.2.1, s.2.2, v.2.1, v.2.2, hs1]⟩
  let B : I → Ω → ℝ := fun v ω => bridgePath W hcont ω v
  have hG : IsGaussianProcess B P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hmem (v : I) : MemLp (B v) 2 P := (hG.hasGaussianLaw_eval v).memLp_two
  have hst : (s : ℝ) ≤ (φ t : ℝ) := by
    dsimp [φ]
    nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]
  have hsu : (s : ℝ) ≤ (φ u : ℝ) := by
    dsimp [φ]
    nlinarith [s.2.1, s.2.2, u.2.1, u.2.2, hs1]
  have hden : 1 - (s : ℝ) ≠ 0 := ne_of_gt (by linarith)
  change cov[B (φ t) - (fun ω => (1 - (t : ℝ)) * B s ω),
    B (φ u) - (fun ω => (1 - (u : ℝ)) * B s ω); P] = _
  rw [covariance_sub_sub (hmem (φ t)) ((hmem s).const_mul (1 - (t : ℝ)))
      (hmem (φ u)) ((hmem s).const_mul (1 - (u : ℝ))),
    covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_left,
    LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont (φ t) (φ u),
    LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont (φ t) s,
    LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont s (φ u),
    LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont s s]
  rcases le_total (t : ℝ) (u : ℝ) with htu | hut
  · have hφtu : (φ t : ℝ) ≤ (φ u : ℝ) := by
      dsimp [φ]
      nlinarith [s.2.1, s.2.2, hs1]
    rw [min_eq_left hφtu, min_eq_right hst, min_eq_left hsu, min_self]
    dsimp [φ]
    field_simp [hden]
    rw [min_eq_left htu]
    ring
  · have hφut : (φ u : ℝ) ≤ (φ t : ℝ) := by
      dsimp [φ]
      nlinarith [s.2.1, s.2.2, hs1]
    rw [min_eq_right hφut, min_eq_right hst, min_eq_left hsu, min_self]
    dsimp [φ]
    field_simp [hden]
    rw [min_eq_right hut]
    ring

/-- The finite-dimensional law of the bridge residual after a deterministic split is that of a
Brownian bridge scaled by the square root of the remaining time. -/
theorem map_postterminalResidual_finDim_eq_scaled_bridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1)
    (J : Finset I) :
    P.map (fun ω => J.restrict (fun t => bridgePath W hcont ω
        ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
          constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩ -
        (1 - (t : ℝ)) * bridgePath W hcont ω s)) =
      P.map (fun ω => J.restrict (fun t => Real.sqrt (1 - (s : ℝ)) *
        bridgePath W hcont ω t)) := by
  let φ (v : I) : I :=
    ⟨(s : ℝ) + (1 - (s : ℝ)) * (v : ℝ), by
      constructor <;> nlinarith [s.2.1, s.2.2, v.2.1, v.2.2, hs1]⟩
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let R : I → Ω → ℝ := fun t ω => B (φ t) ω - (1 - (t : ℝ)) * B s ω
  let c : ℝ := Real.sqrt (1 - (s : ℝ))
  have hB : IsGaussianProcess B P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hR : IsGaussianProcess R P := by
    apply hB.of_isGaussianProcess
    intro t
    let K : Finset I := {φ t, s}
    let pt : K := ⟨φ t, by simp [K]⟩
    let ps : K := ⟨s, by simp [K]⟩
    let L : (K → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj pt - (1 - (t : ℝ)) • ContinuousLinearMap.proj ps
    refine ⟨K, L, ?_⟩
    intro ω
    simp [R, L, K, pt, ps, Finset.restrict]
  have hS : IsGaussianProcess (fun t ω => c * B t ω) P := hB.smul (fun _ => c)
  have hmeanR (t : I) : ∫ ω, R t ω ∂P = ∫ ω, c * B t ω ∂P := by
    have hφint : Integrable (B (φ t)) P :=
      (hB.hasGaussianLaw_eval (φ t)).memLp_two.integrable (by norm_num)
    have hsint : Integrable (B s) P :=
      (hB.hasGaussianLaw_eval s).memLp_two.integrable (by norm_num)
    rw [show (fun ω => R t ω) =
        (fun ω => B (φ t) ω - (1 - (t : ℝ)) * B s ω) by rfl,
      integral_sub hφint (hsint.const_mul _), integral_const_mul,
      show (∫ ω, B (φ t) ω ∂P) = 0 from
        LISPowerLaw.Proofs.BridgeLaw.integral_bridgePath_eq_zero hW hcont (φ t),
      show (∫ ω, B s ω ∂P) = 0 from
        LISPowerLaw.Proofs.BridgeLaw.integral_bridgePath_eq_zero hW hcont s,
      show (∫ ω, c * B t ω ∂P) = c * (∫ ω, B t ω ∂P) by
        exact integral_const_mul c (B t)]
    rw [LISPowerLaw.Proofs.BridgeLaw.integral_bridgePath_eq_zero hW hcont t]
    simp
  have hcovR (t u : I) : cov[R t, R u; P] =
      cov[(fun ω => c * B t ω), (fun ω => c * B u ω); P] := by
    rw [covariance_bridgePath_postterminal_residual hW hcont s t u hs1,
      covariance_const_mul_left, covariance_const_mul_right,
      LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont t u]
    have hc : c ^ 2 = 1 - (s : ℝ) := by
      dsimp [c]
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - (s : ℝ))]
    calc
      (1 - (s : ℝ)) * (min (t : ℝ) (u : ℝ) - (t : ℝ) * (u : ℝ)) =
          c ^ 2 * (min (t : ℝ) (u : ℝ) - (t : ℝ) * (u : ℝ)) := by rw [hc]
      _ = c * (c * (min (t : ℝ) (u : ℝ) - (t : ℝ) * (u : ℝ))) := by ring
  exact LISPowerLaw.Proofs.ExcursionRegularity.map_restrict_eq_of_gaussianProcess_moments
    hR hS hmeanR hcovR J
/-- The complete bridge prefix and the complete residual coordinate process are independent at a
deterministic split time. -/
theorem indepFun_preterminalPath_postterminalResidualProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) :
    IndepFun (fun ω (t : Set.Iic s) => bridgePath W hcont ω t)
      (fun ω (u : Set.Ici s) => bridgePath W hcont ω u -
        ((1 - (u : ℝ)) / (1 - (s : ℝ))) * bridgePath W hcont ω s) P := by
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let X : Set.Iic s → Ω → ℝ := fun t ω => B t.1 ω
  let Y : Set.Ici s → Ω → ℝ := fun u ω => B u.1 ω -
    ((1 - (u.1 : ℝ)) / (1 - (s : ℝ))) * B s ω
  have hB : IsGaussianProcess B P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hJoint : IsGaussianProcess (Sum.elim X Y) P := by
    apply hB.of_isGaussianProcess
    intro i
    cases i with
    | inl t =>
        let Lset : Finset I := {t.1}
        let pt : Lset := ⟨t.1, by simp [Lset]⟩
        let L : (Lset → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj pt
        refine ⟨Lset, L, ?_⟩
        intro ω
        simp [X, L, Lset, pt]
    | inr u =>
        let Lset : Finset I := {u.1, s}
        let pu : Lset := ⟨u.1, by simp [Lset]⟩
        let ps : Lset := ⟨s, by simp [Lset]⟩
        let q : ℝ := (1 - (u.1 : ℝ)) / (1 - (s : ℝ))
        let L : (Lset → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj pu - q • ContinuousLinearMap.proj ps
        refine ⟨Lset, L, ?_⟩
        intro ω
        simp [Y, L, Lset, pu, ps, q, Finset.restrict]
  have hX (t : Set.Iic s) : AEMeasurable (X t) P :=
    (hB.hasGaussianLaw_eval t.1).aemeasurable
  have hY (u : Set.Ici s) : AEMeasurable (Y u) P :=
    ((hB.hasGaussianLaw_eval u.1).aemeasurable).sub
      (((hB.hasGaussianLaw_eval s).aemeasurable).const_mul _)
  have hcross (t : Set.Iic s) (u : Set.Ici s) : cov[X t, Y u; P] = 0 := by
    change cov[(fun ω => B t.1 ω), (fun ω => B u.1 ω -
      ((1 - (u.1 : ℝ)) / (1 - (s : ℝ))) * B s ω); P] = 0
    exact covariance_bridgePath_preterminal_postterminal_residual
      (a := t.1) (s := s) (c := u.1) hW hcont t.property u.property hs1
  exact hJoint.indepFun_of_covariance_eq_zero hX hY hcross

/-- The unit-interval parametrization of the bridge prefix through time `s`. -/
noncomputable def bridgePrefixTimeMap (s : I) : C(I, I) := by
  have htime : Continuous (fun t : I => (s : ℝ) * (t : ℝ)) :=
    continuous_const.mul continuous_subtypeVal
  have hmul (t : I) : (s : ℝ) * (t : ℝ) ≤ (s : ℝ) := by
    calc
      (s : ℝ) * (t : ℝ) ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 s.2.1
      _ = (s : ℝ) := mul_one _
  refine ⟨fun t => ⟨(s : ℝ) * (t : ℝ), ?_⟩,
    htime.subtype_mk (fun t => ?_)⟩
  · exact ⟨mul_nonneg s.2.1 t.2.1,
      (hmul t).trans s.2.2⟩
  · exact ⟨mul_nonneg s.2.1 t.2.1,
      (hmul t).trans s.2.2⟩

/-- The bridge remainder on the interval `[s,1]`, with its linear endpoint interpolation removed. -/
noncomputable def postterminalResidualPath {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => W t ω)
    (s : I) (hs1 : (s : ℝ) < 1) (ω : Ω) : C(I, ℝ) := by
  let φ : C(I, I) := by
    have htime : Continuous (fun t : I => (s : ℝ) + (1 - (s : ℝ)) * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul continuous_subtypeVal)
    refine ⟨fun t => ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), ?_⟩,
      htime.subtype_mk (fun t => ?_)⟩
    · constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]
    · constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]
  let θ : C(I, ℝ) := ⟨fun t => 1 - (t : ℝ), continuous_const.sub continuous_subtypeVal⟩
  exact (bridgePath W hcont ω).comp φ -
    ContinuousMap.const I ((bridgePath W hcont ω) s) * θ

/-- As continuous paths, the deterministic bridge prefix and normalized remainder are
independent. -/
theorem indepFun_preterminalBridgePath_normalizedResidualPath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) :
    IndepFun
      (fun ω => (bridgePath W hcont ω).comp (bridgePrefixTimeMap s))
      (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
        postterminalResidualPath hcont s hs1 ω) P := by
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let X : Set.Iic s → Ω → ℝ := fun t ω => B t.1 ω
  let Y : Set.Ici s → Ω → ℝ := fun u ω => B u.1 ω -
    ((1 - (u.1 : ℝ)) / (1 - (s : ℝ))) * B s ω
  let α : C(I, I) := bridgePrefixTimeMap s
  let Ppath : Ω → C(I, ℝ) := fun ω => (bridgePath W hcont ω).comp α
  let Rpath : Ω → C(I, ℝ) := fun ω =>
    ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
      postterminalResidualPath hcont s hs1 ω
  have hind : IndepFun (fun ω t => X t ω) (fun ω u => Y u ω) P :=
    indepFun_preterminalPath_postterminalResidualProcess hW hcont s hs1
  rw [IndepFun_iff_Indep] at hind ⊢
  have hXmeas : Measurable[MeasurableSpace.comap (fun ω t => X t ω) inferInstance]
      (fun ω t => X t ω) := Measurable.of_comap_le le_rfl
  have hYmeas : Measurable[MeasurableSpace.comap (fun ω u => Y u ω) inferInstance]
      (fun ω u => Y u ω) := Measurable.of_comap_le le_rfl
  have hprefixEval (t : I) : Measurable[MeasurableSpace.comap (fun ω t => X t ω) inferInstance]
      (fun ω => (Ppath ω) t) := by
    let v : Set.Iic s := ⟨(α t : I), by
      change (α t : I) ≤ s
      change (s : ℝ) * (t : ℝ) ≤ (s : ℝ)
      calc
        (s : ℝ) * (t : ℝ) ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 s.2.1
        _ = (s : ℝ) := mul_one _⟩
    have heq : (fun ω => (Ppath ω) t) = fun ω => X v ω := by
      funext ω
      simp [Ppath, X, B, v, α]
    rw [heq]
    exact (measurable_pi_apply v).comp hXmeas
  have hresidualEval (t : I) : Measurable[MeasurableSpace.comap (fun ω u => Y u ω) inferInstance]
      (fun ω => (Rpath ω) t) := by
    let z : I := ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
      constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩
    let u : Set.Ici s := ⟨z, by
      change (s : ℝ) ≤ (s : ℝ) + (1 - (s : ℝ)) * (t : ℝ)
      nlinarith [s.2.2, t.2.1, hs1]⟩
    have hcoeff : (1 - (z : ℝ)) / (1 - (s : ℝ)) = 1 - (t : ℝ) := by
      dsimp [z]
      field_simp [ne_of_gt (by linarith : 0 < 1 - (s : ℝ))]
      ring
    have heq : (fun ω => (Rpath ω) t) = fun ω =>
        (Real.sqrt (1 - (s : ℝ))⁻¹) * Y u ω := by
      funext ω
      have hval : postterminalResidualPath hcont s hs1 ω t =
          B z ω - (1 - (t : ℝ)) * B s ω := by
        simp [postterminalResidualPath, z, B, mul_comm]
      change (Real.sqrt (1 - (s : ℝ))⁻¹) *
          postterminalResidualPath hcont s hs1 ω t =
        (Real.sqrt (1 - (s : ℝ))⁻¹) *
          (B z ω - ((1 - (z : ℝ)) / (1 - (s : ℝ))) * B s ω)
      rw [hval, hcoeff]
    rw [heq]
    exact (measurable_const.mul (measurable_pi_apply u)).comp hYmeas
  have hleft : MeasurableSpace.comap Ppath inferInstance ≤
      MeasurableSpace.comap (fun ω t => X t ω) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    simpa only [MeasurableSpace.comap_comp, Function.comp_def] using
      (hprefixEval t).comap_le
  have hright : MeasurableSpace.comap Rpath inferInstance ≤
      MeasurableSpace.comap (fun ω u => Y u ω) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    simpa only [MeasurableSpace.comap_comp, Function.comp_def] using
      (hresidualEval t).comap_le
  exact indep_of_indep_of_le hind hleft hright
/-- The law of the full bridge remainder after a deterministic split is a scaled bridge law. -/
theorem map_postterminalResidualPath_eq_scaled_bridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) :
    P.map (postterminalResidualPath hcont s hs1) =
      P.map (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))) *
        bridgePath W hcont ω) := by
  let R : Ω → C(I, ℝ) := postterminalResidualPath hcont s hs1
  let S : Ω → C(I, ℝ) := fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))) *
    bridgePath W hcont ω
  have hBpath : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hR : AEMeasurable R P := by
    apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
    intro t
    let pt : I := ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
      constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩
    have hpt : pt =
        ⟨(s : ℝ) + (t : ℝ) * (1 - (s : ℝ)), by
          constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩ := by
      apply Subtype.ext
      ring
    have hEval : AEMeasurable (fun ω => bridgePath W hcont ω
        pt) P :=
      (continuous_eval_const _).measurable.aemeasurable.comp_aemeasurable hBpath
    have hS : AEMeasurable (fun ω => bridgePath W hcont ω s) P :=
      (continuous_eval_const s).measurable.aemeasurable.comp_aemeasurable hBpath
    have hcoord : (fun ω => R ω t) = (fun ω => bridgePath W hcont ω pt -
        (1 - (t : ℝ)) * bridgePath W hcont ω s) := by
      funext ω
      simp [R, postterminalResidualPath, pt, hpt, mul_comm]
    exact hcoord ▸ hEval.sub (hS.const_mul _)
  have hScaled : AEMeasurable S P := by
    apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
    intro t
    exact (continuous_const.mul (continuous_eval_const t)).measurable.aemeasurable.comp_aemeasurable
      hBpath
  refine LISPowerLaw.Proofs.LawTransfer.continuousPath_map_eq_of_finDim_map_eq
    R S hR hScaled ?_
  intro J
  simpa [R, S, postterminalResidualPath, mul_comm] using
    map_postterminalResidual_finDim_eq_scaled_bridge hW hcont s hs1 J

/-- Normalizing the deterministic bridge remainder by its residual time gives a standard
Brownian bridge path. -/
theorem map_postterminalResidualPath_normalized_eq_bridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) :
    P.map (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
        postterminalResidualPath hcont s hs1 ω) =
      P.map (fun ω => bridgePath W hcont ω) := by
  let c : ℝ := Real.sqrt (1 - (s : ℝ))
  let R : Ω → C(I, ℝ) := postterminalResidualPath hcont s hs1
  let S : Ω → C(I, ℝ) := fun ω => ContinuousMap.const I c * bridgePath W hcont ω
  let T : C(I, ℝ) → C(I, ℝ) := fun f => ContinuousMap.const I c⁻¹ * f
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hT : Measurable T := by
    apply Continuous.measurable
    fun_prop
  have hRpath : AEMeasurable R P := by
    apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
    intro t
    have hBpath : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
      LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
    have hEval : AEMeasurable (fun ω => bridgePath W hcont ω
        ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
          constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩) P :=
      (continuous_eval_const _).measurable.aemeasurable.comp_aemeasurable hBpath
    have hS : AEMeasurable (fun ω => bridgePath W hcont ω s) P :=
      (continuous_eval_const s).measurable.aemeasurable.comp_aemeasurable hBpath
    have hcoord : (fun ω => R ω t) = (fun ω => bridgePath W hcont ω
        ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
          constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]⟩ -
        (1 - (t : ℝ)) * bridgePath W hcont ω s) := by
      funext ω
      simp [R, postterminalResidualPath, mul_comm]
    exact hcoord ▸ hEval.sub (hS.const_mul _)
  have hSp : AEMeasurable S P := by
    have hBpath : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
      LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
    apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
    intro t
    exact (continuous_const.mul (continuous_eval_const t)).measurable.aemeasurable.comp_aemeasurable
      hBpath
  have hEq : (fun ω => T (S ω)) = fun ω => bridgePath W hcont ω := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp [T, S, c]
    field_simp [hc]
  have hstart : (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
      postterminalResidualPath hcont s hs1 ω) = fun ω => T (R ω) := by
    funext ω
    simp [T, R, c]
  calc
    P.map (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
        postterminalResidualPath hcont s hs1 ω) = P.map (fun ω => T (R ω)) := by
      rw [hstart]
    _ = (P.map R).map T :=
      (hT.aemeasurable.map_map_of_aemeasurable hRpath).symm
    _ = (P.map S).map T := by rw [map_postterminalResidualPath_eq_scaled_bridge hW hcont s hs1]
    _ = P.map (fun ω => T (S ω)) :=
      hT.aemeasurable.map_map_of_aemeasurable hSp
    _ = P.map (fun ω => bridgePath W hcont ω) := by rw [hEq]

end LISPowerLaw.Proofs.BridgeDecomp

end
