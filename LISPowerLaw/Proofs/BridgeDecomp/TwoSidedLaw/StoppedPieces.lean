module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.StoppedLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp.HitSplit

noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}



def readFront (d : (I × C(I, ℝ) × C(I, ℝ))) : (ℝ≥0 → ℝ) := fun x =>
  d.2.1 (Set.projIcc 0 1 zero_le_one (min (x : ℝ) (d.1 : ℝ) / (d.1 : ℝ)))

theorem measurable_readFront : Measurable readFront := by
  apply measurable_pi_iff.mpr
  intro x
  have ht : Measurable (fun d : (I × C(I, ℝ) × C(I, ℝ)) => (d.1 : ℝ)) :=
    continuous_subtypeVal.measurable.comp measurable_fst
  have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  exact eval_meas.comp ((measurable_fst.comp measurable_snd).prodMk
    (hproj.comp ((measurable_const.min ht).div ht)))

theorem readFront_eq (f b : C(I, ℝ)) (y : ℝ) (hs : -y < f 0) :
    readFront (fwdHit f y, front (fwdHit f y) f, b) = fwdPiece f y := by
  funext x
  let t := fwdHit f y
  have ht : 0 < (t : ℝ) := fwdHit_pos_of_start_above hs
  have hm : min (x : ℝ) (t : ℝ) / (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min x.coe_nonneg t.property.1) ht.le,
      (div_le_one ht).mpr (min_le_right _ _)⟩
  change front t f (Set.projIcc 0 1 zero_le_one (min (x : ℝ) (t : ℝ) / (t : ℝ))) = _
  rw [Set.projIcc_of_mem zero_le_one hm]
  exact bridgePrefix_eval_normalized_clamp t ht x

/-- Use the physical clock on the stopped prefix. The endpoint in the density is now
exactly the barrier. -/
theorem pieces (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a y : ℝ) (hy : 0 < y) (H : I × (ℝ≥0 → ℝ) × C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ f, (let g := endpointShiftedBridgePath f a
           let t := fwdHit g y
           if (t : ℝ) < 1 then H (t, fwdPiece g y, residual t f) else 0) ∂bridgeLaw P hc =
    ∫⁻ z, (let t := fwdHit z.1 y
           if (t : ℝ) < 1 then density a t (-y) * H (t, fwdPiece z.1 y, z.2) else 0)
      ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  let K : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞ := fun d => H (d.1, readFront d, d.2.2)
  have hK : Measurable K := hH.comp (measurable_fst.prodMk
    (measurable_readFront.prodMk (measurable_snd.comp measurable_snd)))
  refine Eq.trans ?_ ((stopped hW hc a y hy K hK).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [bridge_ends hW hc] with f hf
    have hs : -y < endpointShiftedBridgePath f a 0 := by
      simpa [endpointShiftedBridgePath, hf.1] using neg_lt_zero.mpr hy
    simp only [left, K, readFront_eq _ _ _ hs]
  · have := bridge_prob hW hc
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (motion_start hW hc)] with z hz
    have hs : -y < z.1 0 := by
      change z.1 0 = 0 at hz
      rw [hz]
      exact neg_lt_zero.mpr hy
    simp only [right, K, readFront_eq _ _ _ hs, weight]
    split
    next ht =>
      obtain ⟨u, -, hu⟩ := (fwdHit_le_iff_exists_of_lt_one ht).mp
        (le_refl (fwdHit z.1 y))
      rw [fwdHit_eq_level ⟨u, hu⟩ hs]
    next => rfl

/-- Restricting a unit Brownian motion to a fraction of the time interval has
the same law as multiplying the whole unit path by the square root of that fraction. -/
theorem scaling (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (c : I) (hc0 : 0 < (c : ℝ)) (H : C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ f, H (Real.sqrt c • f) ∂motionLaw P hc =
      ∫⁻ f, H (front c f) ∂motionLaw P hc := by
  let r : ℝ≥0 := ⟨c, c.2.1⟩
  let V := fun t ω => (Real.sqrt (r : ℝ))⁻¹ * W (r * t) ω
  have hv : IsBrownianReal V P := hW.smul (show r ≠ 0 from ne_of_gt hc0)
  have cv : ∀ ω, Continuous fun t => V t ω := fun ω =>
    continuous_const.mul ((hc ω).comp (continuous_const.mul continuous_id))
  have he := unitIntervalPath_law_eq_of_brownian W V hW hv hc cv
  have hL : Measurable (fun f : C(I, ℝ) => H (Real.sqrt c • f)) := hH.comp (by fun_prop)
  have hR : Measurable (fun f => H (front c f)) := hH.comp
    (continuous_front.measurable.comp (measurable_const.prodMk measurable_id))
  unfold motionLaw
  conv_lhs => rw [he]
  rw [lintegral_map' hL.aemeasurable (aemeasurable_unitIntervalPath hv cv),
    lintegral_map' hR.aemeasurable (aemeasurable_unitIntervalPath hW hc)]
  apply lintegral_congr
  intro ω
  apply congrArg H
  ext t
  have ht : r * (t : ℝ).toNNReal = ((c : ℝ) * (t : ℝ)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ t.2.1, Real.coe_toNNReal _ (mul_nonneg c.2.1 t.2.1)]
    rfl
  change Real.sqrt (c : ℝ) * ((Real.sqrt (c : ℝ))⁻¹ * W (r * (t : ℝ).toNNReal) ω) =
    W ((c : ℝ) * (t : ℝ)).toNNReal ω
  rw [ht, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hc0).ne']

theorem hit_front (c : I) (hc : 0 < (c : ℝ)) (f : C(I, ℝ)) (y : ℝ) :
    ((fwdHit (front c f) y : ℝ) < 1 ↔ (fwdHit f y : ℝ) < c) ∧
    ((fwdHit f y : ℝ) < c → (fwdHit (front c f) y : ℝ) = (fwdHit f y : ℝ) / c) := by
  let t := fwdHit f y
  let u := fwdHit (front c f) y
  have lower (h : (u : ℝ) < 1) : (t : ℝ) ≤ (c : ℝ) * (u : ℝ) := by
    obtain ⟨v, -, hv⟩ := (fwdHit_le_iff_exists_of_lt_one h).mp (le_refl u)
    exact fwdHit_le_of_mem (f := f) (t := bridgePrefixTimeMap c u)
      (fwdHit_spec (f := front c f) ⟨v,hv⟩)
  have upper (h : (t : ℝ) < c) : (u : ℝ) ≤ (t : ℝ) / c := by
    let v : I := ⟨(t : ℝ) / c, div_nonneg t.2.1 hc.le, (div_le_one hc).mpr h.le⟩
    have he : bridgePrefixTimeMap c v = t :=
      Subtype.ext (mul_div_cancel₀ _ hc.ne')
    obtain ⟨w, -, hw⟩ := (fwdHit_le_iff_exists_of_lt_one (h.trans_le c.2.2)).mp (le_refl t)
    apply (show u ≤ v → (u : ℝ) ≤ (t : ℝ) / c from fun h => h)
    apply fwdHit_le_of_mem
    change f (bridgePrefixTimeMap c v) ≤ -y
    rw [he]
    exact fwdHit_spec ⟨w, hw⟩
  have hl (h : (t : ℝ) < c) : (u : ℝ) < 1 := (upper h).trans_lt ((div_lt_one hc).mpr h)
  refine ⟨⟨fun h => (lower h).trans_lt (mul_lt_of_lt_one_right hc h), hl⟩, fun h => ?_⟩
  exact le_antisymm (upper h) ((div_le_iff₀ hc).mpr (by rw [mul_comm]; exact lower (hl h)))

def physical (c : I) (p : (ℝ≥0 → ℝ)) : (ℝ≥0 → ℝ) :=
  fun x => p ((x : ℝ) / (c : ℝ)).toNNReal

theorem physical_front (c : I) (hc : 0 < (c : ℝ)) (f : C(I, ℝ)) (y : ℝ)
    (h : (fwdHit f y : ℝ) < c) :
    physical c (fwdPiece (front c f) y) = fwdPiece f y := by
  funext x
  let u := fwdHit (front c f) y
  let t := fwdHit f y
  have hm : min ((x : ℝ) / c) (u : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (div_nonneg x.coe_nonneg hc.le) u.2.1, (min_le_right _ _).trans u.2.2⟩
  have hn : min (x : ℝ) (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min x.coe_nonneg t.2.1, (min_le_right _ _).trans t.2.2⟩
  unfold physical fwdPiece
  rw [Real.coe_toNNReal _ (div_nonneg x.coe_nonneg hc.le),
    Set.projIcc_of_mem zero_le_one hm, Set.projIcc_of_mem zero_le_one hn]
  apply congrArg f
  apply Subtype.ext
  change (c : ℝ) * min ((x : ℝ) / c) (u : ℝ) = min (x : ℝ) (t : ℝ)
  rw [show (u : ℝ) = (t : ℝ) / c from (hit_front c hc f y).2 h,
    mul_min_of_nonneg _ _ hc.le, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']

theorem scaled_hit (k : ℝ) (hk : 0 < k) (f : C(I, ℝ)) (y : ℝ) :
    fwdHit (k • f) y = fwdHit f (y / k) := by
  unfold fwdHit
  congr 1
  ext u
  change k * f u ≤ -y ↔ f u ≤ -(y / k)
  rw [← neg_div, le_div_iff₀ hk, mul_comm]

theorem scaled_piece (k : ℝ) (hk : 0 < k) (f : C(I, ℝ)) (y : ℝ) :
    fwdPiece (k • f) y = fun x => k * fwdPiece f (y / k) x := by
  funext x
  simp only [fwdPiece, scaled_hit k hk]
  rfl

theorem scaling_pair (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (c : I) (hc0 : 0 < (c : ℝ)) (H : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ z, H (Real.sqrt c • z.1, z.2) ∂(motionLaw P hc).prod (bridgeLaw P hc) =
      ∫⁻ z, H (front c z.1, z.2) ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  have := bridge_prob hW hc
  have hl : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => H (Real.sqrt c • z.1, z.2)) :=
    hH.comp (by fun_prop)
  have hr : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => H (front c z.1, z.2)) := hH.comp
    ((continuous_front.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  rw [lintegral_prod _ hl.aemeasurable, lintegral_prod _ hr.aemeasurable]
  exact scaling hW hc c hc0 (fun f => ∫⁻ b, H (f,b) ∂bridgeLaw P hc) hH.lintegral_prod_right'

def shifted (c : I) (y : ℝ) (b : C(I, ℝ)) :=
  endpointShiftedBridgePath (Real.sqrt c • b) (-y)

theorem shifted_eq (c : I) (hc : 0 < (c : ℝ)) (y : ℝ) (b : C(I, ℝ)) :
    shifted c y b = Real.sqrt c • endpointShiftedBridgePath b (-(y / Real.sqrt c)) := by
  ext u
  simp [shifted, endpointShiftedBridgePath]
  field_simp [(Real.sqrt_pos.mpr hc).ne']

def secondWeight (c : I) (y t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - t / (c : ℝ)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (y ^ 2 / (2 * (c : ℝ))))

theorem density_second (c : I) (hc : 0 < (c : ℝ)) (y : ℝ) (u : I) (t : ℝ)
    (hu : (u : ℝ) = t / c) :
    density (-(y / Real.sqrt c)) u (-(y / Real.sqrt c)) = secondWeight c y t := by
  simp only [density, secondWeight, sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, zero_add, neg_sq, div_pow, Real.sq_sqrt hc.le, hu]
  rw [show y ^ 2 / (c : ℝ) / 2 = y ^ 2 / (2 * (c : ℝ)) by ring]

theorem measurable_physical (c : I) : Measurable (physical c) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem second (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (c : I) (hc0 : 0 < (c : ℝ)) (y : ℝ) (hy : 0 < y)
    (H : (ℝ≥0 → ℝ) × C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ b, (let g := shifted c y b
           let u := fwdHit g y
           if (u : ℝ) < 1 then H (physical c (fwdPiece g y), residual u b) else 0)
        ∂bridgeLaw P hc =
    ∫⁻ z, (if (fwdHit z.1 y : ℝ) < c then
        secondWeight c y (fwdHit z.1 y) * H (fwdPiece z.1 y, z.2) else 0)
      ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  let k := Real.sqrt (c : ℝ)
  have hk : 0 < k := Real.sqrt_pos.mpr hc0
  let q := y / k
  let K : I × (ℝ≥0 → ℝ) × C(I, ℝ) → ℝ≥0∞ :=
    fun d => H (physical c (fun x => k * d.2.1 x), d.2.2)
  have hK : Measurable K := by
    have hm : Measurable (fun d : I × (ℝ≥0 → ℝ) × C(I, ℝ) => fun x => k * d.2.1 x) :=
      measurable_pi_iff.mpr fun x => measurable_const.mul
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
    exact hH.comp (((measurable_physical c).comp hm).prodMk (measurable_snd.comp measurable_snd))
  let J : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞ := fun z =>
    if (fwdHit z.1 y : ℝ) < 1 then density (-q) (fwdHit z.1 y) (-q) *
      H (physical c (fwdPiece z.1 y), z.2) else 0
  have hJ : Measurable J := by
    have ht : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => fwdHit z.1 y) :=
      (measurable_fwdHit y).comp measurable_fst
    exact Measurable.ite (measurableSet_lt (continuous_subtypeVal.measurable.comp ht)
      measurable_const) (((measurable_density (-q)).comp (ht.prodMk measurable_const)).mul
        (hH.comp (((measurable_physical c).comp ((measurable_fwdPiece y).comp
          measurable_fst)).prodMk measurable_snd))) measurable_const
  refine Eq.trans ?_ ((pieces hW hc (-q) q (div_pos hy hk) K hK).trans ?_)
  · apply lintegral_congr
    intro b
    simp only [shifted_eq c hc0, scaled_hit _ hk, scaled_piece _ hk, K, q, k]
  refine Eq.trans ?_ ((scaling_pair hW hc c hc0 J hJ).trans ?_)
  · apply lintegral_congr
    intro z
    simp only [J, scaled_hit _ hk, scaled_piece _ hk, K, q, k]
  · apply lintegral_congr
    intro z
    simp only [J, (hit_front c hc0 z.1 y).1]
    split
    next h =>
      rw [physical_front c hc0 _ _ h,
        density_second c hc0 y _ _ ((hit_front c hc0 z.1 y).2 h)]
    next => rfl

end

end LISPowerLaw.Proofs.BridgeDecomp.HitSplit

end
