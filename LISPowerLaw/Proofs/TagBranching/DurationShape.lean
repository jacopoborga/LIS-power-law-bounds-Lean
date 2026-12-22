module

public import LISPowerLaw.Proofs.TagBranching.ReflectedTest
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelStoppedPathFactorization

/-! Change variables from the barrier y to y √L, where L is the unit-barrier duration.
The inverse Jacobian weights the normalized child. Only the new variable and the independent
middle bridge enter the outside integral. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


def shapeWeight (φ : ChildSpace → ℝ≥0∞) (X : SplitPaths) : ℝ≥0∞ :=
  φ (rationalRawSplit 1 X) * ENNReal.ofReal (√(splitLength 1 X))⁻¹

def outsideWeight (ψ : ℝ × OutsideSpace → ℝ≥0∞) (M : C(I, ℝ)) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi (0 : ℝ), durationKernel ψ (x ^ 2) M

theorem measurable_shapeWeight {φ : ChildSpace → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (shapeWeight φ) := by
  exact (hφ.comp (measurable_rationalRawSplit 1)).mul
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp (measurable_splitLength 1)).inv)

theorem measurable_outsideWeight {ψ : ℝ × OutsideSpace → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (outsideWeight ψ) := by
  unfold outsideWeight
  apply Measurable.lintegral_prod_right
  exact (measurable_durationKernel hψ).comp
    ((measurable_snd.pow_const (2 : ℕ)).prodMk measurable_fst)

private theorem dilate_integral (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ∫⁻ y in Set.Ioi (0 : ℝ), f (y * a) =
      ENNReal.ofReal a⁻¹ * ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have him : (fun x => x * a⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hu (inv_pos.mpr ha)
    · intro hx
      exact ⟨x * a, mul_pos hx ha, mul_inv_cancel_right₀ ha.ne' x⟩
  have ht := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Set.Ioi 0) (f := fun x => x * a⁻¹) (f' := fun _ => a⁻¹) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id' x).mul_const a⁻¹).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_right_cancel₀ (inv_ne_zero ha.ne') h) (fun y => f (y * a))
  rw [him, abs_of_pos (inv_pos.mpr ha)] at ht
  simp only [inv_mul_cancel_right₀ ha.ne'] at ht
  rw [ht, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem integrate_duration_kernel {φ : ChildSpace → ℝ≥0∞}
    {ψ : ℝ × OutsideSpace → ℝ≥0∞} (hψ : Measurable ψ)
    (X : SplitPaths) (M : C(I, ℝ)) :
    ∫⁻ y in Set.Ioi (0 : ℝ), φ (rationalRawSplit 1 X) *
        durationKernel ψ (y ^ 2 * splitLength 1 X) M =
      shapeWeight φ X * outsideWeight ψ M := by
  have hm : Measurable (fun y : ℝ => durationKernel ψ (y ^ 2 * splitLength 1 X) M) :=
    (measurable_durationKernel hψ).comp (show Measurable (fun y : ℝ => (y ^ 2 * splitLength 1 X, M)) by fun_prop)
  rw [lintegral_const_mul _ hm, shapeWeight, mul_assoc]
  by_cases hp : 0 < splitLength 1 X
  · have hd := dilate_integral (fun x => durationKernel ψ (x ^ 2) M) (Real.sqrt_pos.mpr hp)
    simp only [mul_pow, Real.sq_sqrt hp.le] at hd
    exact congrArg (fun v => φ (rationalRawSplit 1 X) * v) hd
  · have hz : splitLength 1 X = 0 :=
      le_antisymm (not_lt.mp hp) (by unfold splitLength; positivity)
    simp [hz, durationKernel]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hi : iIndepFun (fun i ω t => W i t ω) P)
    {φ : ChildSpace → ℝ≥0∞} {ψ : ℝ × OutsideSpace → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
include hc hB in
theorem aemeasurable_stops (y : ℝ) : AEMeasurable (stops W y) P := by
  have h (i : Fin 3) : AEMeasurable (fun ω => stopBelow (W i · ω) y) P :=
    (measurable_stopBelow y).comp_aemeasurable
      (aemeasurable_continuous_path_locallyCompact
        (X := fun ω t => W i t ω) (fun t => (hB i).aemeasurable t) (hc i))
  exact (h 1).prodMk (h 2)

include hB hi in
theorem duration_shape_factor (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ ω, φ (rationalRawSplit 1 (stops W 1 ω)) *
      durationKernel ψ (y ^ 2 * splitLength 1 (stops W 1 ω))
        (bridgePath (W 0) (hc 0) ω) ∂P =
    (∫⁻ ω, shapeWeight φ (stops W 1 ω) ∂P) *
      ∫⁻ ω, outsideWeight ψ (bridgePath (W 0) (hc 0) ω) ∂P := by
  let B := bridgePath (W 0) (hc 0)
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  have hX := aemeasurable_stops W hc hB 1
  have hM : AEMeasurable B P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath (hB 0) (hc 0)
  have hx : AEMeasurable (fun p : ℝ × Ω => stops W 1 p.2) (μ.prod P) :=
    hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm : AEMeasurable (fun p : ℝ × Ω => B p.2) (μ.prod P) :=
    hM.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hr := (measurable_splitLength 1).comp_aemeasurable hx
  have ht : AEMeasurable (fun p : ℝ × Ω => p.1 ^ 2 * splitLength 1 (stops W 1 p.2))
      (μ.prod P) := (measurable_fst.pow_const (2 : ℕ)).aemeasurable.mul hr
  have hf := ((hφ.comp (measurable_rationalRawSplit 1)).comp_aemeasurable hx).mul
    ((measurable_durationKernel hψ).comp_aemeasurable (ht.prodMk hm))
  rw [lintegral_lintegral_swap (f := fun y ω => φ (rationalRawSplit 1 (stops W 1 ω)) *
    durationKernel ψ (y ^ 2 * splitLength 1 (stops W 1 ω)) (B ω)) hf]
  refine (lintegral_congr (fun ω => integrate_duration_kernel (φ := φ) hψ (stops W 1 ω) (B ω))).trans ?_
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
    ((measurable_shapeWeight hφ).comp_aemeasurable hX)
    ((measurable_outsideWeight hψ).comp_aemeasurable hM)
    ((indepFun_brownianStoppedPaths_bridgePath W hc hB hi 1).comp
      (measurable_shapeWeight hφ) (measurable_outsideWeight hψ))

end

end LISPowerLaw.Proofs.TagBranching

end
