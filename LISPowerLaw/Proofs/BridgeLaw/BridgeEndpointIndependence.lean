module

public import Mathlib.Probability.BrownianMotion.Basic
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Proofs.Regularity.BrownianBridge
public import LISPowerLaw.Proofs.Regularity.BrownianMinima

/-! The continuous Brownian bridge is independent of the terminal Brownian value. This is the
Gaussian-process decomposition input for the reflection-principle route to the bridge maximum. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

/-- A Brownian bridge path is independent of the terminal value of its Brownian motion. -/
theorem indepFun_bridgePath_terminal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    IndepFun (fun ω => W 1 ω) (fun ω => bridgePath W hcont ω) P := by
  let X : Unit → Ω → ℝ := fun _ ω => W 1 ω
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let H : Sum Unit I → Ω → ℝ := Sum.elim X B
  let hpre := hW.toIsPreBrownianReal
  have hjoint : IsGaussianProcess H P := by
    apply hpre.isGaussianProcess.of_isGaussianProcess
    intro i
    cases i with
    | inl u =>
        let times : Finset ℝ≥0 := {1}
        refine ⟨times, {
          toFun := fun z => z ⟨1, by simp [times]⟩
          map_add' := by intro z w; simp
          map_smul' := by intro a z; simp }, ?_⟩
        intro ω
        simp [H, X, times]
    | inr t =>
        let s : ℝ≥0 := (t : ℝ).toNNReal
        let times : Finset ℝ≥0 := {s, 1}
        refine ⟨times, {
          toFun := fun z => z ⟨s, by simp [times]⟩ - (t : ℝ) * z ⟨1, by simp [times]⟩
          map_add' := by
            intro z w
            simp only [Pi.add_apply]
            ring
          map_smul' := by intro a z; simp; ring }, ?_⟩
        intro ω
        simp [H, B, X, s, bridgePath, times]
  have hcov : ∀ u : Unit, ∀ t : I, cov[X u, B t; P] = 0 := by
    intro u t
    let s : ℝ≥0 := (t : ℝ).toNNReal
    have hmem (r : ℝ≥0) : MemLp (W r) 2 P :=
      hpre.isGaussianProcess.hasGaussianLaw_eval r |>.memLp_two
    change cov[W 1, W s - (fun ω => (t : ℝ) * W 1 ω); P] = 0
    rw [covariance_sub_right (hmem 1) (hmem s) ((hmem 1).const_mul (t : ℝ)),
      covariance_const_mul_right, hpre.covariance_eval, hpre.covariance_eval]
    have hts : s ≤ 1 := by
      change (s : ℝ) ≤ 1
      rw [show (s : ℝ) = (t : ℝ) from Real.coe_toNNReal _ t.2.1]
      exact t.2.2
    have hst : (s : ℝ) = (t : ℝ) := Real.coe_toNNReal _ t.2.1
    rw [min_eq_right hts, min_self]
    rw [hst]
    norm_num
  have hcoord : IndepFun (fun ω u => X u ω) (fun ω t => B t ω) P :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hjoint
      (fun _ => hpre.aemeasurable 1) (fun t => by
        dsimp [B]
        exact (hW.aemeasurable _).sub
          (aemeasurable_const.mul (hW.aemeasurable 1))) hcov
  have hcoord' := hcoord.comp (measurable_pi_apply ()) measurable_id
  have hcoord'' : IndepFun (fun ω => W 1 ω) (fun ω t => B t ω) P := by
    simpa [X, Function.comp_def] using hcoord'
  have hBmeas : Measurable[MeasurableSpace.comap (fun ω t => B t ω) inferInstance]
      (fun ω t => B t ω) := Measurable.of_comap_le le_rfl
  have hpair : IndepFun (fun ω => W 1 ω)
      (fun ω => (bridgePath W hcont ω, (0 : C(Unit, ℝ)))) P := by
    apply LISPowerLaw.Proofs.Regularity.indepFun_continuousMap_pair_of_eval hcoord''
    · intro t
      simpa [Function.comp_def, B] using (measurable_pi_apply t).comp hBmeas
    · intro t
      exact measurable_const
  have hfst := hpair.comp measurable_id measurable_fst
  simpa [Function.comp_def] using hfst

/-- The joint law of the bridge and terminal value is the product of their marginal laws. -/
theorem hasLaw_bridgePath_terminal_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    HasLaw (fun ω => (bridgePath W hcont ω, W 1 ω))
      ((P.map (fun ω => bridgePath W hcont ω)).prod (gaussianReal 0 1)) P := by
  have hB : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hZ : AEMeasurable (fun ω => W 1 ω) P := hW.aemeasurable 1
  have hZlaw := hW.hasLaw_eval 1
  have hInd : IndepFun (fun ω => bridgePath W hcont ω) (fun ω => W 1 ω) P :=
    (indepFun_bridgePath_terminal hW hcont).symm
  refine ⟨hB.prodMk hZ, ?_⟩
  rw [hInd.map_prod_eq_prod_map_map hB hZ]
  rw [← hZlaw.map_eq]
/-- The covariance kernel of a Brownian bridge built from Brownian motion. -/
theorem covariance_bridgePath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (s t : I) :
    cov[(fun ω => bridgePath W hcont ω s), (fun ω => bridgePath W hcont ω t); P] =
      min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  let s' : ℝ≥0 := (s : ℝ).toNNReal
  let t' : ℝ≥0 := (t : ℝ).toNNReal
  let hpre := hW.toIsPreBrownianReal
  have hs1 : s' ≤ 1 := by
    change (s' : ℝ) ≤ 1
    rw [show (s' : ℝ) = (s : ℝ) from Real.coe_toNNReal _ s.2.1]
    exact s.2.2
  have ht1 : t' ≤ 1 := by
    change (t' : ℝ) ≤ 1
    rw [show (t' : ℝ) = (t : ℝ) from Real.coe_toNNReal _ t.2.1]
    exact t.2.2
  have hscoe : (s' : ℝ) = (s : ℝ) := Real.coe_toNNReal _ s.2.1
  have htcoe : (t' : ℝ) = (t : ℝ) := Real.coe_toNNReal _ t.2.1
  have hmem (r : ℝ≥0) : MemLp (W r) 2 P :=
    hpre.isGaussianProcess.hasGaussianLaw_eval r |>.memLp_two
  change cov[W s' - (fun ω => (s : ℝ) * W 1 ω),
    W t' - (fun ω => (t : ℝ) * W 1 ω); P] = _
  rw [covariance_sub_sub (hmem s') ((hmem 1).const_mul (s : ℝ))
    (hmem t') ((hmem 1).const_mul (t : ℝ)),
    covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, hpre.covariance_eval, hpre.covariance_eval,
    hpre.covariance_eval]
  rw [covariance_const_mul_left, hpre.covariance_eval]
  rw [min_eq_left hs1, min_eq_right ht1, min_self]
  rw [NNReal.coe_min]
  simp only [hscoe, htcoe]
  have hmul : (t : ℝ) * (s : ℝ) = (s : ℝ) * (t : ℝ) := mul_comm _ _
  simp only [NNReal.coe_one, mul_one]
  rw [hmul]
  ring

end LISPowerLaw.Proofs.BridgeLaw

end
