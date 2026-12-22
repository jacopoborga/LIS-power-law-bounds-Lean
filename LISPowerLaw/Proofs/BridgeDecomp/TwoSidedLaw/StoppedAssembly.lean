module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.StoppedPieces
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TwoSidedDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp.HitSplit

noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}



theorem reverse_piece (f : C(I, ℝ)) (y : ℝ) : fwdPiece (reversePath f) y = bwdPiece f y := by
  funext x
  let t := fwdHit (reversePath f) y
  have hm : min (x : ℝ) (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min x.coe_nonneg t.2.1, (min_le_right _ _).trans t.2.2⟩
  have hn : max (1 - (x : ℝ)) (bwdHit f y : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(bwdHit f y).2.1.trans (le_max_right _ _),
      max_le (sub_le_self _ x.coe_nonneg) (bwdHit f y).2.2⟩
  unfold fwdPiece bwdPiece
  rw [Set.projIcc_of_mem zero_le_one hm, Set.projIcc_of_mem zero_le_one hn]
  apply congrArg f
  apply Subtype.ext
  change 1 - min (x : ℝ) (t : ℝ) = max (1 - (x : ℝ)) (bwdHit f y : ℝ)
  rw [bwdHit_eq_reverse_fwdHit]
  change _ = max (1 - (x : ℝ)) (1 - (t : ℝ))
  rcases le_total (x : ℝ) (t : ℝ) with h | h
  · rw [min_eq_left h, max_eq_left (sub_le_sub_left h 1)]
  · rw [min_eq_right h, max_eq_right (sub_le_sub_left h 1)]

theorem shifted_residual (f : C(I, ℝ)) (s : I) (hs : (s : ℝ) < 1) (y : ℝ)
    (hy : f s = -y) :
    shifted (reversePoint s) y (residual s f) = front (reversePoint s) (reversePath f) := by
  have hp : 0 < (reversePoint s : ℝ) := sub_pos.mpr hs
  rw [shifted_eq _ hp, residual_eq s hs, ← neg_div]
  change Real.sqrt (1 - (s : ℝ)) • endpointShiftedBridgePath _
    (-y / Real.sqrt (1 - (s : ℝ))) = _
  rw [reverse_normalizedBridgeRemainder_endpointShift f s hs y hy]
  ext u
  change Real.sqrt (1 - (s : ℝ)) *
      ((Real.sqrt (1 - (s : ℝ)))⁻¹ * f (reversePostterminalTimeMap s u)) =
    f (reversePoint (bridgePrefixTimeMap (reversePoint s) u))
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne']
  apply congrArg f
  apply Subtype.ext
  change (s : ℝ) + (1 - (s : ℝ)) * (1 - (u : ℝ)) = 1 - (1 - (s : ℝ)) * (u : ℝ)
  ring

theorem residual_middle (f : C(I, ℝ)) (y : ℝ) (hgap : fwdHit f y < bwdHit f y)
    (hs : -y < f 0) (he : -y < f 1) :
    let s := fwdHit f y
    let c := reversePoint s
    let u := fwdHit (front c (reversePath f)) y
    ⇑(residual u (residual s f)) = midPiece f y := by
  let s := fwdHit f y
  let c := reversePoint s
  let u := fwdHit (front c (reversePath f)) y
  have h1 : (s : ℝ) < 1 := lt_of_lt_of_le (show (s : ℝ) < (bwdHit f y : ℝ) from hgap)
    (bwdHit f y).2.2
  have hc : 0 < (c : ℝ) := sub_pos.mpr h1
  have hrev : (fwdHit (reversePath f) y : ℝ) < c := by
    rw [bwdHit_eq_reverse_fwdHit] at hgap
    change (s : ℝ) < 1 - (fwdHit (reversePath f) y : ℝ) at hgap
    change _ < 1 - (s : ℝ)
    linarith
  have hu : (u : ℝ) < 1 := (hit_front c hc _ _).1.mpr hrev
  have htime : (u : ℝ) = (1 - (bwdHit f y : ℝ)) / (1 - (s : ℝ)) := by
    rw [bwdHit_eq_reverse_fwdHit]
    simp only [reversePoint, ContinuousMap.coe_mk, sub_sub_cancel]
    exact (hit_front c hc _ _).2 hrev
  have h := reverse_second_splitRemainder_eq_midPiece f y hgap hs he
  dsimp only at h
  rw [endpointShiftedBridgeRemainder_eq_standard] at h
  change ⇑(residual u (residual s f)) = _
  rw [residual_eq u hu, residual_eq s h1]
  convert h using 1
  congr 3
  exact Subtype.ext htime

/-- ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞) of the second split, parametrized by the first split time and stopped path. -/
def afterFirst (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (z : I × (ℝ≥0 → ℝ) × C(I, ℝ)) :=
  let c := reversePoint z.1
  let g := shifted c y z.2.2
  let u := fwdHit g y
  if (u : ℝ) < 1 then G (z.2.1, physical c (fwdPiece g y), ⇑(residual u z.2.2)) else 0

theorem measurable_afterFirst (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (hG : Measurable G) :
    Measurable (afterFirst y G) := by
  let c := fun z : I × (ℝ≥0 → ℝ) × C(I, ℝ) => reversePoint z.1
  let g := fun z => shifted (c z) y z.2.2
  let u := fun z => fwdHit (g z) y
  have hcm : Measurable c := reversePoint.continuous.measurable.comp measurable_fst
  have hcr := continuous_subtypeVal.measurable.comp hcm
  have hg : Measurable g := (continuous_shift (-y)).measurable.comp
    ((Real.continuous_sqrt.measurable.comp hcr).smul (measurable_snd.comp measurable_snd))
  have hu : Measurable u := (measurable_fwdHit y).comp hg
  have hur := continuous_subtypeVal.measurable.comp hu
  have hr : Measurable (fun z => residual (u z) z.2.2) :=
    measurable_residual.comp (hu.prodMk (measurable_snd.comp measurable_snd))
  have hrc : Measurable (fun z => ⇑(residual (u z) z.2.2)) :=
    measurable_pi_iff.mpr fun x => (continuous_eval_const x).measurable.comp hr
  have hp : Measurable (fun z => physical (c z) (fwdPiece (g z) y)) := by
    apply measurable_pi_iff.mpr
    intro x
    have ht : Measurable (fun z => Set.projIcc 0 1 zero_le_one
        (min (((x : ℝ) / (c z : ℝ)).toNNReal : ℝ) (u z : ℝ))) :=
      continuous_projIcc.measurable.comp ((NNReal.continuous_coe.measurable.comp
        (continuous_real_toNNReal.measurable.comp (measurable_const.div hcr))).min hur)
    exact eval_meas.comp (hg.prodMk ht)
  exact Measurable.ite (measurableSet_lt hur measurable_const)
    (hG.comp ((measurable_fst.comp measurable_snd).prodMk (hp.prodMk hrc))) measurable_const

theorem identify (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (f : C(I, ℝ)) (hs : -y < f 0) (he : -y < f 1) :
    (if (fwdHit f y : ℝ) < 1 then
      afterFirst y G (fwdHit f y, fwdPiece f y, residual (fwdHit f y) f) else 0) =
    if fwdHit f y < bwdHit f y then
      G (fwdPiece f y, bwdPiece f y, midPiece f y) else 0 := by
  by_cases h : (fwdHit f y : ℝ) < 1
  · rw [ite_eq_left h]
    obtain ⟨v,-,hv⟩ := (fwdHit_le_iff_exists_of_lt_one h).mp (le_refl (fwdHit f y))
    have hl := fwdHit_eq_level (f := f) (y := y) ⟨v,hv⟩ hs
    let c := reversePoint (fwdHit f y)
    have hc : 0 < (c : ℝ) := sub_pos.mpr h
    have hiff : (fwdHit (reversePath f) y : ℝ) < c ↔ fwdHit f y < bwdHit f y := by
      rw [bwdHit_eq_reverse_fwdHit]
      change (fwdHit (reversePath f) y : ℝ) < 1 - (fwdHit f y : ℝ) ↔
        (fwdHit f y : ℝ) < 1 - (fwdHit (reversePath f) y : ℝ)
      constructor <;> intro hh <;> linarith
    simp only [afterFirst, shifted_residual f _ h y hl]
    have ht := (hit_front c hc (reversePath f) y).1.trans hiff
    by_cases hh : fwdHit f y < bwdHit f y
    · rw [ite_eq_left (ht.mpr hh), ite_eq_left hh, physical_front c hc _ _ (hiff.mpr hh),
        reverse_piece, residual_middle f y hh hs he]
    · rw [ite_eq_right (mt ht.mp hh), ite_eq_right hh]
  · have hn : ¬ fwdHit f y < bwdHit f y :=
      fun hh => h (lt_of_lt_of_le (show (fwdHit f y : ℝ) < (bwdHit f y : ℝ) from hh)
        (bwdHit f y).2.2)
    simp [h, hn]

def independent (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (z : C(I, ℝ) × C(I, ℝ) × C(I, ℝ)) : ℝ≥0∞ :=
  let s := fwdHit z.2.1 y
  let t := fwdHit z.2.2 y
  if (s : ℝ) + (t : ℝ) < 1 then
    ENNReal.ofReal ((1 - ((s : ℝ) + (t : ℝ))) ^ (-(1 / 2 : ℝ))) *
      G (fwdPiece z.2.1 y, fwdPiece z.2.2 y, ⇑z.1) else 0

theorem measurable_independent (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (hG : Measurable G) :
    Measurable (independent y G) := by
  have h := continuous_subtypeVal.measurable.comp (measurable_fwdHit y)
  have ht : Measurable (fun z : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) =>
      (fwdHit z.2.1 y : ℝ) + (fwdHit z.2.2 y : ℝ)) :=
    (h.comp (measurable_fst.comp measurable_snd)).add
      (h.comp (measurable_snd.comp measurable_snd))
  have he : Measurable (fun z : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) => ⇑z.1) :=
    measurable_pi_iff.mpr fun x => (continuous_eval_const x).measurable.comp measurable_fst
  have htest := hG.comp (((measurable_fwdPiece y).comp
    (measurable_fst.comp measurable_snd)).prodMk (((measurable_fwdPiece y).comp
    (measurable_snd.comp measurable_snd)).prodMk he))
  exact Measurable.ite (measurableSet_lt ht measurable_const)
    ((ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.sub ht).pow_const (-(1 / 2 : ℝ)))).mul htest) measurable_const

theorem combine (s t : I) (y : ℝ) (h : (s : ℝ) + (t : ℝ) < 1) :
    density 0 s (-y) * secondWeight (reversePoint s) y (t : ℝ) =
      ENNReal.ofReal ((1 - ((s : ℝ) + (t : ℝ))) ^ (-(1 / 2 : ℝ))) := by
  have hs : (s : ℝ) < 1 := by linarith [t.2.1]
  have ha : (t : ℝ) / (1 - (s : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1 - (s : ℝ)) * (1 - (t : ℝ) / (1 - (s : ℝ))) =
      1 - ((s : ℝ) + (t : ℝ)) := by
    rw [mul_sub, mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
    ring
  simpa [density, secondWeight, reversePoint, he] using
    ennreal_product_hit_endpoint_densities (y := y) hs ha

def once (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (z : C(I, ℝ) × C(I, ℝ)) : ℝ≥0∞ :=
  let t := fwdHit z.1 y
  if (t : ℝ) < 1 then density 0 t (-y) * afterFirst y G (t, fwdPiece z.1 y, z.2) else 0

theorem measurable_once (y : ℝ) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (hG : Measurable G) :
    Measurable (once y G) := by
  have ht : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => fwdHit z.1 y) :=
    (measurable_fwdHit y).comp measurable_fst
  exact Measurable.ite (measurableSet_lt (continuous_subtypeVal.measurable.comp ht)
    measurable_const) (((measurable_density 0).comp (ht.prodMk measurable_const)).mul
    ((measurable_afterFirst y G hG).comp
      (ht.prodMk (((measurable_fwdPiece y).comp measurable_fst).prodMk measurable_snd))))
    measurable_const

theorem once_eq (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (y : ℝ) (hy : 0 < y) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (hG : Measurable G) (f : C(I, ℝ)) :
    ∫⁻ b, once y G (f,b) ∂bridgeLaw P hc =
      ∫⁻ z, independent y G (z.2, f, z.1) ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  let s := fwdHit f y
  let c := reversePoint s
  let H : (ℝ≥0 → ℝ) × C(I, ℝ) → ℝ≥0∞ := fun z => G (fwdPiece f y, z.1, ⇑z.2)
  have he : Measurable (fun z : (ℝ≥0 → ℝ) × C(I, ℝ) => ⇑z.2) :=
    measurable_pi_iff.mpr fun x => (continuous_eval_const x).measurable.comp measurable_snd
  have hH : Measurable H := hG.comp (measurable_const.prodMk (measurable_fst.prodMk he))
  by_cases hs : (s : ℝ) < 1
  · have hc0 : 0 < (c : ℝ) := sub_pos.mpr hs
    have hm : Measurable (fun b : C(I, ℝ) => afterFirst y G (s, fwdPiece f y, b)) :=
      (measurable_afterFirst y G hG).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have h₂ := second hW hc c hc0 y hy H hH
    let F : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞ := fun z =>
      if (fwdHit z.1 y : ℝ) < c then secondWeight c y (fwdHit z.1 y) *
        H (fwdPiece z.1 y, z.2) else 0
    have hF : Measurable F := by
      have ht : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => (fwdHit z.1 y : ℝ)) :=
        continuous_subtypeVal.measurable.comp ((measurable_fwdHit y).comp measurable_fst)
      have hw : Measurable (secondWeight c y) := by unfold secondWeight; fun_prop
      exact Measurable.ite (measurableSet_lt ht measurable_const) ((hw.comp ht).mul
        (hH.comp (((measurable_fwdPiece y).comp measurable_fst).prodMk measurable_snd)))
        measurable_const
    have hi : ∫⁻ b, afterFirst y G (s, fwdPiece f y, b) ∂bridgeLaw P hc =
        ∫⁻ z, F z ∂(motionLaw P hc).prod (bridgeLaw P hc) := h₂
    simp only [once, ite_eq_left (show (fwdHit f y : ℝ) < 1 from hs)]
    rw [lintegral_const_mul _ hm, hi, ← lintegral_const_mul _ hF]
    apply lintegral_congr
    intro z
    have hiff : (fwdHit z.1 y : ℝ) < c ↔ (s : ℝ) + (fwdHit z.1 y : ℝ) < 1 := by
      change _ < 1 - (s : ℝ) ↔ _
      constructor <;> intro h <;> linarith
    unfold F independent
    dsimp only
    by_cases h : (s : ℝ) + (fwdHit z.1 y : ℝ) < 1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← mul_assoc, combine s _ y h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
  · have hn (z : C(I, ℝ) × C(I, ℝ)) : ¬ (fwdHit f y : ℝ) + (fwdHit z.1 y : ℝ) < 1 :=
      fun h => hs (lt_of_le_of_lt (le_add_of_nonneg_right (fwdHit z.1 y).2.1) h)
    simp only [once, independent, ite_eq_right
      (show ¬ (fwdHit f y : ℝ) < 1 from hs)]
    simp [hn]

/-- The two-hit identity as an equality on the canonical product of continuous path spaces. -/
theorem canonical (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (y : ℝ) (hy : 0 < y) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (hG : Measurable G) :
    ∫⁻ f, (if fwdHit f y < bwdHit f y then
      G (fwdPiece f y, bwdPiece f y, midPiece f y) else 0) ∂bridgeLaw P hc =
    ∫⁻ z, independent y G z
      ∂(bridgeLaw P hc).prod ((motionLaw P hc).prod (motionLaw P hc)) := by
  have := bridge_prob hW hc
  have := motion_prob hW hc
  have h₁ := pieces hW hc 0 y hy _ (measurable_afterFirst y G hG)
  have hz (f : C(I, ℝ)) : endpointShiftedBridgePath f 0 = f := by simp [endpointShiftedBridgePath]
  simp only [hz] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [bridge_ends hW hc] with f hf
    exact (identify y G f (by rw [hf.1]; linarith) (by rw [hf.2]; linarith)).symm
  have hm := measurable_independent y G hG
  refine (lintegral_prod (μ := motionLaw P hc) (ν := bridgeLaw P hc)
    _ (measurable_once y G hG).aemeasurable).trans ?_
  rw [lintegral_prod_symm _ hm.aemeasurable, lintegral_prod _
    (hm.lintegral_prod_left' (μ := bridgeLaw P hc)).aemeasurable]
  apply lintegral_congr
  intro f
  refine (once_eq hW hc y hy G hG f).trans ?_
  have h : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => independent y G (z.2, f, z.1)) :=
    hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  exact lintegral_prod _ h.aemeasurable

end

end LISPowerLaw.Proofs.BridgeDecomp.HitSplit

end
