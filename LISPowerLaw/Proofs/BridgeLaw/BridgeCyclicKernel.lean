module

public import LISPowerLaw.Proofs.BridgeLaw.BridgeEndpointIndependence
public import LISPowerLaw.Proofs.BridgeLaw.BridgeGaussianity
public import LISPowerLaw.Proofs.Brownian.VervaatContinuous
public import LISPowerLaw.Proofs.Regularity.BrownianGerm

/-! The covariance kernel of a Brownian bridge is invariant under a fixed cyclic shift after
subtracting the value at the shift point. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

/-- The representative in `[0,1]` of a cyclically shifted real coordinate, allowing the endpoint
representative `1` at the identified seam. -/
noncomputable def cyclicRepresentative (τ u : ℝ) : ℝ :=
  if τ + u < 1 then τ + u else τ + u - 1

/-- The cyclic shift as a point of the unit interval. -/
noncomputable def cyclicPoint (τ u : I) : I :=
  ⟨cyclicRepresentative (τ : ℝ) (u : ℝ), by
    unfold cyclicRepresentative
    by_cases h : (τ : ℝ) + (u : ℝ) < 1
    · simp only [ite_eq_left h]
      constructor <;> linarith [τ.2.1, u.2.1]
    · have h' : 1 ≤ (τ : ℝ) + (u : ℝ) := le_of_not_gt h
      simp only [ite_eq_right h]
      constructor <;> linarith [τ.2.2, u.2.2, h']⟩

private lemma continuous_fractEval_of_endpoints_eq (f : C(I, ℝ)) (hend : f 0 = f 1) :
    Continuous fun x : ℝ => f (Set.projIcc 0 1 zero_le_one (Int.fract x)) := by
  set G : ℝ → ℝ := fun x => f (Set.projIcc 0 1 zero_le_one x) with hG
  have hGc : Continuous G := f.continuous.comp continuous_projIcc
  have h01 : G 0 = G (0 + 1) := by
    simp only [hG, zero_add]
    have e0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by
      apply Subtype.ext
      simp
    have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by
      apply Subtype.ext
      simp
    rw [e0, e1]
    exact hend
  have hc := AddCircle.liftIco_continuous (p := (1 : ℝ)) (a := 0) (f := G)
    h01 hGc.continuousOn
  have hfun : (fun x : ℝ => f (Set.projIcc 0 1 zero_le_one (Int.fract x))) =
      AddCircle.liftIco 1 0 G ∘ (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) := by
    funext x
    have hmem : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hquot : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) =
        ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [Int.fract, AddCircle.coe_sub]
      have hfloor : ((⌊x⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨⌊x⌋, by simp⟩
      rw [hfloor, sub_zero]
    simp only [Function.comp_apply, hquot, AddCircle.liftIco_coe_apply hmem]
    rw [hG]
  rw [hfun]
  exact hc.comp continuous_quotient_mk'

/-- At matching endpoints, the formula for a cyclic representative agrees under evaluation
with the fractional-part rotation, including the identified endpoint. -/
theorem cyclicPoint_eval_eq_rotate {f : C(I, ℝ)} (hend : f 0 = f 1) (τ t : I) :
    f (cyclicPoint τ t) =
      f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t) := by
  let q : ℝ := (τ : ℝ) + (t : ℝ)
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith [τ.2.1, t.2.1]
  have hq₂ : q ≤ 2 := by dsimp [q]; linarith [τ.2.2, t.2.2]
  by_cases hq₁ : q < 1
  · have hrot := LISPowerLaw.Proofs.Regularity.rotateUnitInterval_eq_of_add_lt hq₀ hq₁
    have hcyc : (cyclicPoint τ t : ℝ) = q := by
      simp [cyclicPoint, cyclicRepresentative, q, hq₁]
    have hp : cyclicPoint τ t = LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t := by
      apply Subtype.ext
      rw [hcyc, hrot]
    exact congrArg f hp
  · by_cases hq₂' : q < 2
    · have hrot := LISPowerLaw.Proofs.Regularity.rotateUnitInterval_eq_of_add_gt_one
        (le_of_not_gt hq₁) hq₂'
      have hcyc : (cyclicPoint τ t : ℝ) = q - 1 := by
        simp [cyclicPoint, cyclicRepresentative, q, hq₁]
      have hp : cyclicPoint τ t = LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t := by
        apply Subtype.ext
        rw [hcyc, hrot]
      exact congrArg f hp
    · have hq : q = 2 := le_antisymm hq₂ (le_of_not_gt hq₂')
      have hτ : τ = 1 := by
        apply Subtype.ext
        dsimp [q] at hq
        apply le_antisymm τ.2.2
        linarith [t.2.2]
      have ht : t = 1 := by
        apply Subtype.ext
        dsimp [q] at hq
        apply le_antisymm t.2.2
        linarith [τ.2.2]
      subst τ
      subst t
      change f (cyclicPoint 1 1) = f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval 1 1)
      have hleft : cyclicPoint (1 : I) 1 = 1 := by
        apply Subtype.ext
        simp [cyclicPoint, cyclicRepresentative]
      have hright : LISPowerLaw.Proofs.Regularity.rotateUnitInterval (1 : I) 1 = 0 := by
        apply Subtype.ext
        simp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
      rw [hleft, hright]
      exact hend.symm

/-- Composition of a continuous path with a fixed cyclic rotation is continuous when its
endpoints agree. -/
theorem continuous_cyclicPoint_eval (f : C(I, ℝ)) (hend : f 0 = f 1) (τ : I) :
    Continuous fun t : I => f (cyclicPoint τ t) := by
  have hfract := continuous_fractEval_of_endpoints_eq f hend
  have hrot : Continuous fun t : I => f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t) := by
    change Continuous fun t : I => f
      (Set.projIcc 0 1 zero_le_one (Int.fract ((τ : ℝ) + (t : ℝ))))
    exact hfract.comp (continuous_const.add continuous_subtypeVal)
  apply hrot.congr
  intro t
  exact (cyclicPoint_eval_eq_rotate hend τ t).symm

/-- The shifted path is continuous when the original bridge has matching endpoints. -/
theorem continuous_cyclicShiftPath (f : C(I, ℝ)) (hend : f 0 = f 1) (τ : I) :
    Continuous fun t : I => f (cyclicPoint τ t) - f τ :=
  (continuous_cyclicPoint_eval f hend τ).sub continuous_const

/-- A cyclically shifted Brownian bridge has a measurable continuous-path version. -/
theorem exists_measurable_cyclicShift_bridgePath_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (τ : I) :
    ∃ X : Ω → C(I, ℝ), Measurable X ∧
      ∀ᵐ ω ∂P, ∀ t : I,
        X ω t = bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ := by
  let Z : Ω → I → ℝ := fun ω t =>
    bridgePath W hcont ω (cyclicPoint τ t) - bridgePath W hcont ω τ
  have hB : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hZnull : NullMeasurable Z P := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply nullMeasurable_generateFrom
    rintro s ⟨t, A, hA, rfl⟩
    exact ((continuous_eval_const (cyclicPoint τ t)).measurable.aemeasurable
      |>.comp_aemeasurable hB).sub
        ((continuous_eval_const τ).measurable.aemeasurable |>.comp_aemeasurable hB)
      |>.nullMeasurable hA
  have hZcont : ∀ᵐ ω ∂P, Continuous (Z ω) := by
    filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
      with ω hend
    exact continuous_cyclicShiftPath (bridgePath W hcont ω) hend τ
  have hZ : AEMeasurable Z P := hZnull.aemeasurable_of_aerange
    (t := {g : I → ℝ | Continuous g}) (by
      filter_upwards [hZcont] with ω hω
      exact hω)
  obtain ⟨X, hX, hXeq⟩ :=
    LISPowerLaw.Proofs.Regularity.exists_measurable_continuous_path_version hZ hZcont
  refine ⟨X, hX, ?_⟩
  filter_upwards [hXeq] with ω hω t
  exact congrFun hω t

/-- The Brownian bridge covariance kernel is invariant under cyclic shift. -/
theorem bridgeKernel_cyclicRepresentative (τ s t : ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (min (cyclicRepresentative τ s) (cyclicRepresentative τ t) -
        cyclicRepresentative τ s * cyclicRepresentative τ t) -
      (min (cyclicRepresentative τ s) τ - cyclicRepresentative τ s * τ) -
      (min τ (cyclicRepresentative τ t) - τ * cyclicRepresentative τ t) +
      (min τ τ - τ * τ) = min s t - s * t := by
  unfold cyclicRepresentative
  by_cases hs : τ + s < 1
  · by_cases ht : τ + t < 1
    · simp only [ite_eq_left hs, ite_eq_left ht]
      by_cases hst : s ≤ t
      · rw [min_eq_left (show τ + s ≤ τ + t by linarith),
          min_eq_right (show τ ≤ τ + s by linarith),
          min_eq_left (show τ ≤ τ + t by linarith), min_self, min_eq_left hst]
        ring
      · have hts : t ≤ s := le_of_not_ge hst
        rw [min_eq_right (show τ + t ≤ τ + s by linarith),
          min_eq_right (show τ ≤ τ + s by linarith),
          min_eq_left (show τ ≤ τ + t by linarith), min_self, min_eq_right hts]
        ring
    · have ht₀' : 1 ≤ τ + t := le_of_not_gt ht
      have hst : s ≤ t := by linarith
      simp only [ite_eq_left hs, ite_eq_right ht]
      rw [min_eq_right (show τ + t - 1 ≤ τ + s by linarith),
        min_eq_right (show τ ≤ τ + s by linarith),
        min_eq_right (show τ + t - 1 ≤ τ by linarith), min_self, min_eq_left hst]
      ring
  · by_cases ht : τ + t < 1
    · have hs₀' : 1 ≤ τ + s := le_of_not_gt hs
      have hts : t ≤ s := by linarith
      simp only [ite_eq_right hs, ite_eq_left ht]
      rw [min_eq_left (show τ + s - 1 ≤ τ + t by linarith),
        min_eq_left (show τ + s - 1 ≤ τ by linarith),
        min_eq_left (show τ ≤ τ + t by linarith), min_self, min_eq_right hts]
      ring
    · have hs₀' : 1 ≤ τ + s := le_of_not_gt hs
      have ht₀' : 1 ≤ τ + t := le_of_not_gt ht
      simp only [ite_eq_right hs, ite_eq_right ht]
      by_cases hst : s ≤ t
      · rw [min_eq_left (show τ + s - 1 ≤ τ + t - 1 by linarith),
          min_eq_left (show τ + s - 1 ≤ τ by linarith),
          min_eq_right (show τ + t - 1 ≤ τ by linarith), min_self, min_eq_left hst]
        ring
      · have hts : t ≤ s := le_of_not_ge hst
        rw [min_eq_right (show τ + t - 1 ≤ τ + s - 1 by linarith),
          min_eq_left (show τ + s - 1 ≤ τ by linarith),
          min_eq_right (show τ + t - 1 ≤ τ by linarith), min_self, min_eq_right hts]
        ring

/-- Covariances of bridge coordinates are unchanged by shifting both coordinates cyclically and
subtracting the value at the shift point. -/
theorem covariance_cyclicShift_coordinates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : I → Ω → ℝ}
    (hmem : ∀ u, MemLp (B u) 2 P)
    (hcov : ∀ u v, cov[B u, B v; P] = min (u : ℝ) (v : ℝ) - (u : ℝ) * (v : ℝ))
    (τ s t rS rT : I)
    (hS : (rS : ℝ) = cyclicRepresentative (τ : ℝ) (s : ℝ))
    (hT : (rT : ℝ) = cyclicRepresentative (τ : ℝ) (t : ℝ)) :
    cov[(fun ω => B rS ω - B τ ω), (fun ω => B rT ω - B τ ω); P] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  change cov[B rS - B τ, B rT - B τ; P] = _
  rw [covariance_sub_sub (hmem rS) (hmem τ) (hmem rT) (hmem τ),
    hcov rS rT, hcov rS τ, hcov τ rT, hcov τ τ]
  rw [hS, hT]
  exact bridgeKernel_cyclicRepresentative (τ : ℝ) (s : ℝ) (t : ℝ)
    s.2.1 s.2.2 t.2.1 t.2.2

/-- A Brownian bridge remains covariance-stationary under a fixed cyclic shift. -/
theorem covariance_cyclicShift_bridge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (τ s t : I) :
    cov[(fun ω => bridgePath W hcont ω (cyclicPoint τ s) -
          bridgePath W hcont ω τ),
        (fun ω => bridgePath W hcont ω (cyclicPoint τ t) -
          bridgePath W hcont ω τ); P] = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  have hmem (u : I) : MemLp (fun ω => bridgePath W hcont ω u) 2 P :=
    (isGaussianProcess_bridgePath hW hcont).hasGaussianLaw_eval u |>.memLp_two
  exact covariance_cyclicShift_coordinates hmem (covariance_bridgePath hW hcont)
    τ s t (cyclicPoint τ s) (cyclicPoint τ t) rfl rfl

/-- Subtracting a fixed coordinate from a reindexed Gaussian process preserves Gaussianity. -/
theorem isGaussianProcess_subtractedReindex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : I → Ω → ℝ}
    (hB : IsGaussianProcess B P) (r : I → I) (τ : I) :
    IsGaussianProcess (fun t ω => B (r t) ω - B τ ω) P := by
  apply hB.of_isGaussianProcess
  intro t
  refine ⟨{r t, τ}, {
    toFun := fun z => z ⟨r t, by simp⟩ - z ⟨τ, by simp⟩
    map_add' := by
      intro z w
      simp only [Pi.add_apply]
      ring
    map_smul' := by
      intro a z
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }, ?_⟩
  intro ω
  simp [Finset.restrict_def]

/-- Every coordinate of the Brownian bridge is centered. -/
theorem integral_bridgePath_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (t : I) :
    ∫ ω, bridgePath W hcont ω t ∂P = 0 := by
  let hpre := hW.toIsPreBrownianReal
  let s : ℝ≥0 := (t : ℝ).toNNReal
  have hsint : Integrable (W s) P :=
    (hpre.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.integrable (by norm_num)
  have hint : Integrable (W 1) P :=
    (hpre.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two.integrable (by norm_num)
  change ∫ ω, W s ω - (t : ℝ) * W 1 ω ∂P = 0
  rw [integral_sub hsint (hint.const_mul (t : ℝ)), integral_const_mul,
    hpre.integral_eval, hpre.integral_eval]
  simp

/-- Every coordinate of a fixed cyclic shift of the Brownian bridge is centered. -/
theorem integral_cyclicShift_bridge_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (τ t : I) :
    ∫ ω, bridgePath W hcont ω (cyclicPoint τ t) -
      bridgePath W hcont ω τ ∂P = 0 := by
  have hmem (u : I) : MemLp (fun ω => bridgePath W hcont ω u) 2 P :=
    (isGaussianProcess_bridgePath hW hcont).hasGaussianLaw_eval u |>.memLp_two
  rw [integral_sub ((hmem (cyclicPoint τ t)).integrable (by norm_num))
      ((hmem τ).integrable (by norm_num))]
  rw [integral_bridgePath_eq_zero hW hcont, integral_bridgePath_eq_zero hW hcont]
  simp
end LISPowerLaw.Proofs.BridgeLaw

end
