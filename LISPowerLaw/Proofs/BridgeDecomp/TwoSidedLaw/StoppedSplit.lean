module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.FiniteGridCoordinates
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.IndependentBridgePaths

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp.HitSplit

noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

/-- Laws of the unit bridge and the driving Brownian path. -/
def bridgeLaw (P : Measure Ω) (hc : ∀ ω, Continuous fun t => W t ω) :=
  P.map (fun ω => bridgePath W hc ω)

def motionLaw (P : Measure Ω) (hc : ∀ ω, Continuous fun t => W t ω) :=
  P.map (fun ω => unitIntervalPath (fun t => W t ω) (hc ω))

def front (t : I) (f : C(I, ℝ)) := f.comp (bridgePrefixTimeMap t)

/-- Extend the reverse normalized remainder to time one by the total inverse. -/
def residual (t : I) (f : C(I, ℝ)) : C(I, ℝ) :=
  ContinuousMap.const I (Real.sqrt (1 - (t : ℝ)))⁻¹ *
    (f.comp (reversePostterminalTimeMap t) -
      ContinuousMap.const I (f t) * ⟨fun u => (u : ℝ), continuous_subtypeVal⟩)

theorem residual_eq (t : I) (ht : (t : ℝ) < 1) (f : C(I, ℝ)) :
    residual t f = reversePath (normalizedBridgeRemainder t ht f) := by
  ext u
  simp [residual, reversePath, normalizedBridgeRemainder, reversePoint,
    reversePostterminalTimeMap]

def density (a : ℝ) (t : I) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - (t : ℝ)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((a - x) ^ 2) / (2 * (1 - (t : ℝ))) + a ^ 2 / 2))

@[fun_prop]
theorem continuous_front : Continuous (fun p : I × C(I, ℝ) => front p.1 p.2) := by
  have ht : Continuous bridgePrefixTimeMap := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk (f := fun z : I × I => (z.1 : ℝ) * (z.2 : ℝ))
    fun_prop
  exact continuous_snd.compCM (ht.comp continuous_fst)

@[fun_prop]
theorem continuous_shift (a : ℝ) : Continuous (fun f : C(I, ℝ) => endpointShiftedBridgePath f a) := by
  unfold endpointShiftedBridgePath
  fun_prop

@[fun_prop]
theorem continuous_reverseTime : Continuous reversePostterminalTimeMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Continuous.subtype_mk (f := fun z : I × I => (z.1 : ℝ) + (1 - (z.1 : ℝ)) * (1 - (z.2 : ℝ)))
  fun_prop

@[fun_prop]
theorem measurable_residual : Measurable (fun p : I × C(I, ℝ) => residual p.1 p.2) := by
  unfold residual
  apply Measurable.mul
  · exact (show Continuous (ContinuousMap.const I : ℝ → C(I, ℝ)) by fun_prop).measurable.comp (by fun_prop)
  · apply Continuous.measurable
    exact (continuous_snd.compCM (continuous_reverseTime.comp continuous_fst)).sub (by fun_prop)

theorem continuousAt_residual (t : I) (ht : (t : ℝ) < 1) (f : C(I, ℝ)) :
    ContinuousAt (fun s => residual s f) t := by
  have hn := (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
  unfold residual
  fun_prop (disch := exact hn)

@[fun_prop]
theorem measurable_density (a : ℝ) : Measurable (fun p : I × ℝ => density a p.1 p.2) := by
  unfold density
  fun_prop

private theorem measurable_density_eval (a : ℝ) (t : I) :
    Measurable (fun f : C(I, ℝ) => density a t (f t)) := by
  have heval : Measurable (fun f : C(I, ℝ) => f t) := (continuous_eval_const t).measurable
  have h := (measurable_density a).comp ((measurable_const (a := t)).prodMk heval)
  dsimp only [Function.comp_def] at h
  exact h

theorem continuousAt_density (a : ℝ) (f : C(I, ℝ)) (t : I) (ht : (t : ℝ) < 1) :
    ContinuousAt (fun s => density a s (f s)) t := by
  have hn := (sub_pos.mpr ht).ne'
  unfold density
  apply ENNReal.continuous_ofReal.continuousAt.comp (f := fun s : I => (1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((a - f s) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))
  fun_prop (disch := first | exact Or.inl hn | positivity | exact hn)

theorem reverse_law (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (F : C(I, ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ f, F (reversePath f) ∂bridgeLaw P hc = ∫⁻ f, F f ∂bridgeLaw P hc := by
  have hb := Regularity.aemeasurable_bridgePath hW hc
  unfold bridgeLaw
  have h : Measurable (fun f => F (reversePath f)) := hF.comp measurable_reversePath
  rw [lintegral_map' h.aemeasurable hb,
    ← map_reversePath_bridgePath_eq hW hc]
  exact (lintegral_map' hF.aemeasurable (measurable_reversePath.comp_aemeasurable hb)).symm

omit [IsProbabilityMeasure P] in
theorem tilted (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a : ℝ) (s : ℝ≥0) (hs1 : s < 1) (H : C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    let t : I := ⟨s, s.coe_nonneg, by exact_mod_cast hs1.le⟩
    ∫⁻ p, H p ∂endpointTiltedPrefixPathLaw P hc s hs1 a =
      ∫⁻ f, density a t (f t) * H (front t f) ∂motionLaw P hc := by
  let t : I := ⟨s, s.coe_nonneg, by exact_mod_cast hs1.le⟩
  have hm := aemeasurable_unitIntervalPath hW hc
  have hx := aemeasurable_preterminalBrownianPath hW hc s hs1
  have hd := aemeasurable_endpointBridgeDensity hW s a
  have hR : Measurable (fun f : C(I, ℝ) => density a t (f t) * H (front t f)) :=
    ((measurable_density a).comp (measurable_const.prodMk (continuous_eval_const t).measurable)).mul
      (hH.comp (continuous_front.measurable.comp (measurable_const.prodMk measurable_id)))
  dsimp only
  unfold endpointTiltedPrefixPathLaw motionLaw
  rw [lintegral_map' hR.aemeasurable hm]
  refine (lintegral_map' hH.aemeasurable
    (hx.mono_ac (withDensity_absolutelyContinuous _ _))).trans ?_
  refine (lintegral_withDensity_eq_lintegral_mul₀ hd (hH.comp_aemeasurable hx)).trans ?_
  apply lintegral_congr
  intro ω
  let p := preterminalBrownianPath hc s hs1.le ω
  change density a t (W s ω) * H p = density a t (W (t : ℝ).toNNReal ω) * H p
  rw [show (t : ℝ).toNNReal = s from Real.toNNReal_coe]

theorem prod_transport (B M Q : Measure C(I, ℝ)) [IsProbabilityMeasure B]
    (a : ℝ) (t : I)
    (hrev : ∀ F : C(I, ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ b, F (reversePath b) ∂B = ∫⁻ b, F b ∂B)
    (hQ : ∀ F : C(I, ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ p, F p ∂Q = ∫⁻ f, density a t (f t) * F (front t f) ∂M)
    (H : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ z, H (z.1, reversePath z.2) ∂Q.prod B =
      ∫⁻ z, density a t (z.1 t) * H (front t z.1, z.2) ∂M.prod B := by
  let H' : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞ := fun p => H (p.1, reversePath p.2)
  have hH' : Measurable H' :=
    hH.comp (measurable_fst.prodMk (measurable_reversePath.comp measurable_snd))
  have hpf : Measurable (front t) :=
    continuous_front.measurable.comp (measurable_const.prodMk measurable_id)
  have hd := measurable_density_eval a t
  have hR : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => density a t (z.1 t) *
      H (front t z.1, z.2)) :=
    (hd.comp measurable_fst).mul (hH.comp ((hpf.comp measurable_fst).prodMk measurable_snd))
  have h1 := lintegral_prod (μ := Q) (ν := B) H' hH'.aemeasurable
  refine h1.trans ?_
  have h2 := hQ (fun p => ∫⁻ b, H' (p,b) ∂B) hH'.lintegral_prod_right'
  refine h2.trans ?_
  have h3 := lintegral_prod (μ := M) (ν := B) _ hR.aemeasurable
  refine Eq.trans ?_ h3.symm
  apply lintegral_congr
  intro f
  have hF : Measurable (fun b => H (front t f, b)) :=
    hH.comp (measurable_const.prodMk measurable_id)
  refine Eq.trans ?_ (lintegral_const_mul (μ := B) (density a t (f t)) hF).symm
  exact congrArg (density a t (f t) * ·) (hrev _ hF)

theorem fixed_rhs (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a : ℝ) (s : ℝ≥0) (hs1 : s < 1)
    (H : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    let t : I := ⟨s, s.coe_nonneg, by exact_mod_cast hs1.le⟩
    ∫⁻ z, H (z.1, reversePath z.2)
      ∂(endpointTiltedPrefixPathLaw P hc s hs1 a).prod (bridgeLaw P hc) =
      ∫⁻ z, density a t (z.1 t) * H (front t z.1, z.2)
        ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  let t : I := ⟨s, s.coe_nonneg, by exact_mod_cast hs1.le⟩
  have : IsProbabilityMeasure (bridgeLaw P hc) :=
    (Measure.isProbabilityMeasure_map_iff (Regularity.aemeasurable_bridgePath hW hc)).2 inferInstance
  exact prod_transport (bridgeLaw P hc) (motionLaw P hc)
    (endpointTiltedPrefixPathLaw P hc s hs1 a) a t
    (reverse_law hW hc) (tilted hW hc a s hs1) H hH

/-- Deterministic split on continuous path space, with the final bridge reversed. -/
theorem fixed (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a : ℝ) (s : ℝ≥0) (hs : 0 < s) (hs1 : s < 1)
    (H : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞) (hH : Measurable H) :
    let t : I := ⟨s, s.coe_nonneg, by exact_mod_cast hs1.le⟩
    ∫⁻ f, H (front t (endpointShiftedBridgePath f a), residual t f) ∂bridgeLaw P hc =
      ∫⁻ z, density a t (z.1 t) * H (front t z.1, z.2)
        ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  let t : I := ⟨s, s.coe_nonneg, by exact_mod_cast hs1.le⟩
  let H' : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞ := fun p => H (p.1, reversePath p.2)
  have hH' : Measurable H' :=
    hH.comp (measurable_fst.prodMk (measurable_reversePath.comp measurable_snd))
  have hb := Regularity.aemeasurable_bridgePath hW hc
  have hpf : Measurable (front t) :=
    continuous_front.measurable.comp (measurable_const.prodMk measurable_id)
  have hr : Measurable (residual t) :=
    measurable_residual.comp (measurable_const.prodMk measurable_id)
  have hL : Measurable (fun f => H (front t (endpointShiftedBridgePath f a), residual t f)) := hH.comp ((hpf.comp (continuous_shift a).measurable).prodMk hr)
  dsimp only
  refine Eq.trans ?_ (fixed_rhs hW hc a s hs1 H hH)
  unfold bridgeLaw
  rw [lintegral_map' hL.aemeasurable hb]
  have h := lintegral_endpointShiftedBridgePath_split_density hW hc hs hs1 a H' hH'
  simp only [endpointShiftedBridgeRemainder_eq_standard] at h
  have ht : (t : ℝ) < 1 := hs1
  simp_rw [residual_eq t ht]
  exact h

def grid (n : ℕ) (y : ℝ) (f : C(I, ℝ)) : I :=
  ⟨dyadicForwardHitTime n y f, NNReal.coe_nonneg _, by
    rw [dyadicForwardHitTime, dyadicStoppingTime_eq_grid]
    exact_mod_cast dyadicGridTimeNN_le_one (dyadicFwdHitIndexNat_le_grid n y f)⟩

def stamp {n : ℕ} (i : InteriorDyadicIndex n) : I :=
  ⟨dyadicStoppingTime n i.val, NNReal.coe_nonneg _,
    by exact_mod_cast (dyadicStoppingTime_pos_lt_one n i.val i.property.1 i.property.2).2.le⟩

theorem grid_tendsto (y : ℝ) (f : C(I, ℝ)) :
    Tendsto (fun n => grid n y f) atTop (𝓝 (fwdHit f y)) :=
  tendsto_subtype_rng.mpr ((continuous_fst.tendsto _).comp (tendsto_dyadic_twoSidedHitTimes y f))

theorem measurable_grid (n : ℕ) (y : ℝ) : Measurable (grid n y) :=
  (NNReal.continuous_coe.measurable.comp (measurable_dyadicForwardHitTime n y)).subtype_mk

theorem stamp_cell {n : ℕ} (i : InteriorDyadicIndex n) (y : ℝ) (f : C(I, ℝ)) :
    front (stamp i) f ∈ dyadicInteriorPreterminalCell n y i ↔
      dyadicFwdHitIndexNat n y f = i.val.val := by
  rw [← dyadicInteriorPreterminalCell_iff_index i]
  have he : front (stamp i) f = dyadicInteriorPreterminalPath n i f := by
    ext u
    apply congrArg f
    apply Subtype.ext
    change (dyadicStoppingTime n i.val : ℝ) * (u : ℝ) = _
    rw [dyadicStoppingTime_eq_grid]
    rfl
  rw [he]


def gate (n : ℕ) (y δ : ℝ) (f : C(I, ℝ)) (F : I → ℝ≥0∞) :=
  if 0 < dyadicFwdHitIndexNat n y f ∧ δ < 1 - (grid n y f : ℝ) then F (grid n y f) else 0

theorem sum_gate (n : ℕ) (y δ : ℝ) (hδ : 0 < δ) (f : C(I, ℝ)) (F : I → ℝ≥0∞) :
    gate n y δ f F = ∑ i : InteriorDyadicIndex n,
      if dyadicFwdHitIndexNat n y f = i.val.val ∧ δ < 1 - (stamp i : ℝ)
      then F (stamp i) else 0 := by
  classical
  have ht (i : InteriorDyadicIndex n) (hi : dyadicFwdHitIndexNat n y f = i.val.val) :
      grid n y f = stamp i := by
    unfold grid stamp dyadicForwardHitTime
    apply Subtype.ext
    simp only [dyadicStoppingTime_eq_grid, hi]
  unfold gate
  split
  next h =>
    have hlt : (dyadicForwardHitTime n y f : ℝ) < 1 := by
      change (grid n y f : ℝ) < 1
      linarith [h.2]
    let i : InteriorDyadicIndex n := ⟨⟨dyadicFwdHitIndexNat n y f,
      Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y f)⟩, h.1,
      (dyadicForwardHitTime_lt_one_iff_index_lt_grid n y f).mp hlt⟩
    rw [Finset.sum_eq_single i]
    · exact (ite_eq_left (And.intro (show dyadicFwdHitIndexNat n y f = i.val.val by rfl) h.2)).symm
    · intro j _ hne
      exact ite_eq_right fun hj => hne (Subtype.ext (Fin.ext hj.1.symm))
    · simp
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    rintro ⟨hi,hd⟩
    exact h ⟨hi.symm ▸ i.property.1, (ht i hi).symm ▸ hd⟩

theorem gate_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (n : ℕ) (y δ : ℝ) (hδ : 0 < δ) (p : X → C(I, ℝ)) (hp : Measurable p)
    (F : X → I → ℝ≥0∞) (hF : ∀ t, Measurable (fun x => F x t)) :
    ∫⁻ x, gate n y δ (p x) (F x) ∂μ =
      ∑ i : InteriorDyadicIndex n, ∫⁻ x,
        (if dyadicFwdHitIndexNat n y (p x) = i.val.val ∧ δ < 1 - (stamp i : ℝ)
        then F x (stamp i) else 0) ∂μ := by
  simp_rw [sum_gate n y δ hδ]
  apply lintegral_finsetSum
  intro i _
  exact Measurable.ite (((measurableSet_eq_fun ((measurable_dyadicFwdHitIndexNat n y).comp hp)
    measurable_const)).inter (MeasurableSet.const _)) (hF _) measurable_const

theorem finite_grid (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a y δ : ℝ) (hδ : 0 < δ) (H : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hH : Measurable H) (n : ℕ) :
    ∫⁻ f, gate n y δ (endpointShiftedBridgePath f a)
      (fun t => H (t, front t (endpointShiftedBridgePath f a), residual t f)) ∂bridgeLaw P hc =
    ∫⁻ z, gate n y δ z.1
      (fun t => density a t (z.1 t) * H (t, front t z.1, z.2))
        ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  classical
  have hl := (continuous_shift a).measurable
  have hp (t : I) : Measurable (front t) :=
    continuous_front.measurable.comp (measurable_const.prodMk measurable_id)
  have hr (t : I) : Measurable (residual t) :=
    measurable_residual.comp (measurable_const.prodMk measurable_id)
  have hd := measurable_density_eval a
  refine (gate_integral (bridgeLaw P hc) n y δ hδ _ hl
    (fun f t => H (t, front t (endpointShiftedBridgePath f a), residual t f))
    (fun t => hH.comp (measurable_const.prodMk (((hp t).comp hl).prodMk (hr t))))).trans ?_
  refine Eq.trans ?_ (gate_integral ((motionLaw P hc).prod (bridgeLaw P hc)) n y δ hδ
    Prod.fst measurable_fst (fun z t => density a t (z.1 t) * H (t, front t z.1, z.2))
    (fun t => ((hd t).comp measurable_fst).mul (hH.comp
      (measurable_const.prodMk (((hp t).comp measurable_fst).prodMk measurable_snd))))).symm
  apply Finset.sum_congr rfl
  intro i _
  let E := dyadicInteriorPreterminalCell n y i
  have hE : MeasurableSet E := measurableSet_preterminalFirstHitCell _ _
  let K : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞ := fun z =>
    if z.1 ∈ E ∧ δ < 1 - (stamp i : ℝ) then H (stamp i, z) else 0
  have hK : Measurable K :=
    Measurable.ite ((hE.preimage measurable_fst).inter (MeasurableSet.const (δ < 1 - (stamp i : ℝ))))
      (hH.comp (measurable_const.prodMk measurable_id)) measurable_const
  obtain ⟨hs,hs1⟩ := dyadicStoppingTime_pos_lt_one n i.val i.property.1 i.property.2
  have he := fixed hW hc a _ hs hs1 K hK
  change (∫⁻ f, K (front (stamp i) (endpointShiftedBridgePath f a), residual (stamp i) f)
    ∂bridgeLaw P hc) = (∫⁻ z, density a (stamp i) (z.1 (stamp i)) *
      K (front (stamp i) z.1, z.2) ∂(motionLaw P hc).prod (bridgeLaw P hc)) at he
  simpa only [K, E, stamp_cell, mul_ite, mul_zero] using he

end

end LISPowerLaw.Proofs.BridgeDecomp.HitSplit

end
