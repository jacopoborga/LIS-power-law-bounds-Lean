module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelPieceRationalHit
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelStoppedRational

/-! Scale the two independent stopped paths to the unit barrier. First scale the clocks,
then cancel the space factor in the joined path. The middle bridge keeps its original clock. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


abbrev SplitPaths := (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)
abbrev ChildSpace := (I → ℝ) × I
abbrev OutsideSpace := ℝ × ℝ × (I → ℝ)

def splitLength (y : ℝ) (z : SplitPaths) : ℝ :=
  (rationalHitBelowNN z.1 y : ℝ) + (rationalHitBelowNN z.2 y : ℝ)

theorem measurable_splitLength (y : ℝ) : Measurable (splitLength y) :=
  (NNReal.continuous_coe.measurable.comp ((measurable_rationalHitBelowNN y).comp
    measurable_fst)).add (NNReal.continuous_coe.measurable.comp
      ((measurable_rationalHitBelowNN y).comp measurable_snd))

def outerScale (y : ℝ) : ℝ≥0 := (y ^ 2).toNNReal⁻¹

theorem outerScale_pos {y : ℝ} (hy : 0 < y) : 0 < outerScale y := by
  unfold outerScale
  positivity

theorem outerScale_coe (y : ℝ) : (outerScale y : ℝ) = (y ^ 2)⁻¹ := by
  rw [outerScale, NNReal.coe_inv, Real.coe_toNNReal _ (sq_nonneg _)]

theorem outerScale_root {y : ℝ} (hy : 0 < y) : √(outerScale y : ℝ) = y⁻¹ := by
  rw [outerScale_coe, Real.sqrt_inv, Real.sqrt_sq hy.le]

variable {Ω : Type*}

def scaleOuter (W : Fin 3 → ℝ≥0 → Ω → ℝ) (y : ℝ) (i : Fin 3) : ℝ≥0 → Ω → ℝ :=
  if i = 0 then W i else unitBrownianRescale (W i) (outerScale y)

theorem scaleOuter_cont (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (y : ℝ) :
    ∀ i ω, Continuous fun t => scaleOuter W y i t ω := by
  intro i ω
  unfold scaleOuter
  split
  · exact hc i ω
  · exact continuous_const.mul ((hc i ω).comp (continuous_const.mul continuous_id))

theorem scaleOuter_brownian [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (W i) P)
    {y : ℝ} (hy : 0 < y) : ∀ i, IsBrownianReal (scaleOuter W y i) P := by
  intro i
  unfold scaleOuter
  split
  · exact hB i
  · exact isBrownianReal_unitBrownianRescale (hB i) (outerScale_pos hy).ne'

theorem scaleOuter_indep [MeasurableSpace Ω] {P : Measure Ω}
    {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hi : iIndepFun (fun i ω t => W i t ω) P)
    (y : ℝ) : iIndepFun (fun i ω t => scaleOuter W y i t ω) P := by
  let F : Fin 3 → (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun i =>
    if i = 0 then id else fun w t => (√(outerScale y : ℝ))⁻¹ * w (outerScale y * t)
  have hm : ∀ i, Measurable (F i) := by
    intro i
    unfold F
    split <;> fun_prop
  convert hi.comp F hm using 1
  funext i ω t
  by_cases h : i = 0 <;> simp [F, scaleOuter, h, unitBrownianRescale]

private theorem scale_clock (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (W · ω)) (hz : W 0 ω = 0) {y : ℝ} (hy : 0 < y) :
    (rationalHitBelowNN (stopBelow (unitBrownianRescale W (outerScale y) · ω) y) y : ℝ) =
      y ^ 2 * (rationalHitBelowNN (stopBelow (W · ω) 1) 1 : ℝ) := by
  have h := rationalHitBelowNN_stopBelow_unitBrownianRescale W ω
    (outerScale_pos hy) hy hz hc
  rw [outerScale_root hy, mul_inv_cancel₀ hy.ne'] at h
  rw [h, rationalHitBelowNN_stopBelow_eq_hitBelow_of_start hc (by rw [hz]; norm_num)]
  change (((outerScale y)⁻¹ * hitBelow (W · ω) 1 : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_mul, NNReal.coe_inv, outerScale_coe, inv_inv]

private theorem scale_eval (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    stopBelow (unitBrownianRescale W (outerScale y) · ω) y
      (max 0 (y ^ 2 * x)).toNNReal =
    y * stopBelow (W · ω) 1 (max 0 x).toNNReal := by
  have ht : outerScale y * (max 0 (y ^ 2 * x)).toNNReal = (max 0 x).toNNReal := by
    rw [show max 0 (y ^ 2 * x) = y ^ 2 * max 0 x by
      rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero],
      Real.toNNReal_mul (sq_nonneg _), ← mul_assoc, outerScale,
      inv_mul_cancel₀ (by positivity), one_mul]
  rw [stopBelow_unitBrownianRescale W ω (outerScale_pos hy), outerScale_root hy,
    inv_inv, mul_inv_cancel₀ hy.ne', ht]

def stops (W : Fin 3 → ℝ≥0 → Ω → ℝ) (y : ℝ) (ω : Ω) : SplitPaths :=
  (stopBelow (W 1 · ω) y, stopBelow (W 2 · ω) y)

theorem scaleOuter_split (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (ω : Ω)
    (h1 : W 1 0 ω = 0) (h2 : W 2 0 ω = 0) {y : ℝ} (hy : 0 < y) :
    splitLength y (stops (scaleOuter W y) y ω) = y ^ 2 * splitLength 1 (stops W 1 ω) ∧
    rationalRawSplit y (stops (scaleOuter W y) y ω) = rationalRawSplit 1 (stops W 1 ω) := by
  let Z := stops (scaleOuter W y) y ω
  let X := stops W 1 ω
  have h₁ : (rationalHitBelowNN Z.1 y : ℝ) =
      y ^ 2 * (rationalHitBelowNN X.1 1 : ℝ) := scale_clock (W 1) ω (hc 1 ω) h1 hy
  have h₂ : (rationalHitBelowNN Z.2 y : ℝ) =
      y ^ 2 * (rationalHitBelowNN X.2 1 : ℝ) := scale_clock (W 2) ω (hc 2 ω) h2 hy
  have hL : splitLength y Z = y ^ 2 * splitLength 1 X := by
    rw [splitLength, h₁, h₂, splitLength, mul_add]
  refine ⟨hL, ?_⟩
  change rationalRawSplit y Z = rationalRawSplit 1 X
  have hc' := scaleOuter_cont W hc y
  rw [rationalRawSplit, rationalRawSplit,
    rawStoppedSplitPair_eq_eval _ _ (continuous_stopBelow (hc' 2 ω))
      (continuous_stopBelow (hc' 1 ω)),
    rawStoppedSplitPair_eq_eval _ _ (continuous_stopBelow (hc 2 ω))
      (continuous_stopBelow (hc 1 ω))]
  let b : ℝ := rationalHitBelowNN X.2 1
  let L := splitLength 1 X
  have hr : y ^ 2 * b / (y ^ 2 * L) = b / L := mul_div_mul_left _ _ (by positivity)
  have hn (a : ℝ) : (y * a + y) / √(y ^ 2 * L) = (a + 1) / √L := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy.le, show y * a + y = y * (a + 1) by ring]
    exact mul_div_mul_left _ _ hy.ne'
  dsimp only [rawStoppedSplitPairEval]
  unfold splitLength at hL
  rw [hL, h₂]
  change ((fun u : I => if (u : ℝ) < y ^ 2 * b / (y ^ 2 * L) then
      (Z.2 (max 0 (y ^ 2 * b - u * (y ^ 2 * L))).toNNReal + y) / √(y ^ 2 * L)
    else (Z.1 (max 0 (u * (y ^ 2 * L) - y ^ 2 * b)).toNNReal + y) / √(y ^ 2 * L)),
      Set.projIcc 0 1 zero_le_one (y ^ 2 * b / (y ^ 2 * L))) = _
  rw [hr]
  refine Prod.ext ?_ rfl
  funext u
  have hb : Z.2 (max 0 (y ^ 2 * (b - u * L))).toNNReal =
      y * X.2 (max 0 (b - u * L)).toNNReal := scale_eval (W 2) ω hy _
  have hf : Z.1 (max 0 (y ^ 2 * (u * L - b))).toNNReal =
      y * X.1 (max 0 (u * L - b)).toNNReal := scale_eval (W 1) ω hy _
  dsimp only
  rw [show y ^ 2 * b - u * (y ^ 2 * L) = y ^ 2 * (b - u * L) by ring,
    show u * (y ^ 2 * L) - y ^ 2 * b = y ^ 2 * (u * L - b) by ring,
    hb, hf, hn, hn]
  rfl

end

end LISPowerLaw.Proofs.TagBranching

end
