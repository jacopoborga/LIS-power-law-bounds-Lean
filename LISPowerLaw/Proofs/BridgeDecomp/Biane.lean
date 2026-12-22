module

public import LISPowerLaw.Proofs.BridgeDecomp.RandomShift

/-! The Vervaat path and the first minimum are independent for a shift-invariant bridge law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

open LISPowerLaw

/-- Biane's recutting argument on a probability space: shift invariance and an almost surely
unique interior minimum imply independence of the Vervaat path and its first argmin. -/
theorem map_vervaat_firstArgmin_of_invariant_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B₀ : Ω → C(I, ℝ)}
    (hB₀ : AEMeasurable B₀ P)
    (hEnd₀ : ∀ᵐ ω ∂P, B₀ ω 0 = B₀ ω 1)
    (hMin : ∀ᵐ ω ∂P,
      (0 < (firstArgmin (B₀ ω) : ℝ) ∧ (firstArgmin (B₀ ω) : ℝ) < 1) ∧
        ∀ s : I, (∀ u : I, B₀ ω s ≤ B₀ ω u) → s = firstArgmin (B₀ ω))
    (hFixed : ∀ v : I,
      P.map (fun ω t => cyclicShift (B₀ ω) v t) =
        (P.map B₀).map (fun f : C(I, ℝ) => (f : I → ℝ))) :
    P.map (fun ω => (vervaat (B₀ ω), firstArgmin (B₀ ω))) =
      (P.map fun ω => vervaat (B₀ ω)).prod (volume : Measure I) := by
  let B : Ω → C(I, ℝ) := hB₀.mk B₀
  have hB : Measurable B := hB₀.measurable_mk
  have hBeq : B₀ =ᵐ[P] B := hB₀.ae_eq_mk
  have hEnd : ∀ᵐ ω ∂P, B ω 0 = B ω 1 := by
    filter_upwards [hEnd₀, hBeq] with ω hend heq
    rw [← heq]
    exact hend
  have hMin' : ∀ᵐ ω ∂P,
      (0 < (firstArgmin (B ω) : ℝ) ∧ (firstArgmin (B ω) : ℝ) < 1) ∧
        ∀ s : I, (∀ u : I, B ω s ≤ B ω u) → s = firstArgmin (B ω) := by
    filter_upwards [hMin, hBeq] with ω hmin heq
    simpa [heq] using hmin
  have hFixed' : ∀ v : I,
      P.map (fun ω t => cyclicShift (B ω) v t) =
        (P.map B).map (fun f : C(I, ℝ) => (f : I → ℝ)) := by
    intro v
    have hshift : (fun ω t => cyclicShift (B ω) v t) =ᵐ[P]
        (fun ω t => cyclicShift (B₀ ω) v t) := by
      filter_upwards [hBeq] with ω heq
      funext t
      rw [heq]
    have hpathlaw : P.map B₀ = P.map B := Measure.map_congr hBeq
    calc
      P.map (fun ω t => cyclicShift (B ω) v t) =
          P.map (fun ω t => cyclicShift (B₀ ω) v t) := Measure.map_congr hshift
      _ = (P.map B₀).map (fun f : C(I, ℝ) => (f : I → ℝ)) := hFixed v
      _ = (P.map B).map (fun f : C(I, ℝ) => (f : I → ℝ)) := by rw [hpathlaw]
  let Q : Measure (Ω × I) := P.prod (volume : Measure I)
  let X : Ω × I → C(I, ℝ) := fun z => B z.1
  let U : Ω × I → I := Prod.snd
  let Z : Ω × I → I → ℝ := fun z t => cyclicShift (B z.1) z.2 t
  have hfst : MeasurePreserving (Prod.fst : Ω × I → Ω) Q P :=
    MeasureTheory.measurePreserving_fst
  have hBmap : AEMeasurable B (Q.map Prod.fst) := by
    rw [hfst.map_eq]
    exact hB.aemeasurable
  have hX : AEMeasurable X Q := hBmap.comp_aemeasurable hfst.quasiMeasurePreserving.aemeasurable
  have hXlaw : Q.map X = P.map B := by
    calc
      Q.map X = (Q.map Prod.fst).map B := by
        symm
        exact Measure.map_map hB measurable_fst
      _ = P.map B := by rw [hfst.map_eq]
  have hU : HasLaw U (volume : Measure I) Q :=
    (MeasureTheory.measurePreserving_snd (μ := P) (ν := (volume : Measure I))).hasLaw
  have hInd : IndepFun X U Q := by
    change (fun z : Ω × I => B z.1) ⟂ᵢ[P.prod (volume : Measure I)] (fun z => z.2)
    exact indepFun_prod hB measurable_id
  have hEndQ : ∀ᵐ z ∂Q, B z.1 0 = B z.1 1 :=
    hfst.quasiMeasurePreserving.ae hEnd
  have hMinQ : ∀ᵐ z ∂Q,
      (0 < (firstArgmin (B z.1) : ℝ) ∧ (firstArgmin (B z.1) : ℝ) < 1) ∧
        ∀ s : I, (∀ u : I, B z.1 s ≤ B z.1 u) → s = firstArgmin (B z.1) :=
    hfst.quasiMeasurePreserving.ae hMin'
  have hZmeas : Measurable Z := by
    apply measurable_pi_iff.mpr
    intro t
    dsimp [Z, cyclicShift]
    let arg : Ω × I → I := fun z =>
      Set.projIcc 0 1 zero_le_one (Int.fract ((z.2 : ℝ) + (t : ℝ)))
    have harg : Measurable arg := by
      exact continuous_projIcc.measurable.comp (measurable_fract.comp
        ((measurable_subtypeVal.comp measurable_snd).add_const (t : ℝ)))
    exact (continuous_eval.measurable.comp (hB.comp measurable_fst |>.prodMk harg)).sub
      (continuous_eval.measurable.comp
        (hB.comp measurable_fst |>.prodMk measurable_snd))
  have hZcont : ∀ᵐ z ∂Q, Continuous (Z z) := by
    filter_upwards [hEndQ] with z hend
    have hEq : Z z = fun t : I =>
        B z.1 (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint z.2 t) - B z.1 z.2 := by
      funext t
      exact cyclicShift_eq_cyclicPoint_eval hend z.2 t
    rw [hEq]
    exact LISPowerLaw.Proofs.BridgeLaw.continuous_cyclicShiftPath (B z.1) hend z.2
  obtain ⟨Y, hYm, hYeq⟩ :=
    LISPowerLaw.Proofs.Regularity.exists_measurable_continuous_path_version
      hZmeas.aemeasurable hZcont
  have hfd : ∀ J : Finset I,
      Q.map (fun z => J.restrict (fun t => Y z t)) =
        Q.map (fun z => J.restrict (fun t => B z.1 t)) := by
    intro J
    let ΦJ : C(I, ℝ) × I → (↑J → ℝ) := fun z =>
      J.restrict (fun t => cyclicShift z.1 z.2 t)
    have hΦJ : Measurable ΦJ := by
      apply measurable_pi_iff.mpr
      intro t
      dsimp [ΦJ, cyclicShift]
      let arg : C(I, ℝ) × I → I := fun z =>
        Set.projIcc 0 1 zero_le_one (Int.fract ((z.2 : ℝ) + (t : ℝ)))
      have harg : Measurable arg := by
        exact continuous_projIcc.measurable.comp (measurable_fract.comp
          ((measurable_subtypeVal.comp measurable_snd).add_const (t : ℝ)))
      exact (continuous_eval.measurable.comp
        (measurable_fst.prodMk harg)).sub
        (continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd))
    let rawRestr : (I → ℝ) → (↑J → ℝ) := fun g => J.restrict g
    have hRaw : Measurable rawRestr := by
      apply measurable_pi_iff.mpr
      intro t
      exact measurable_pi_apply (t : I)
    let coercePath : C(I, ℝ) → (I → ℝ) := fun f => (f : I → ℝ)
    have hCoerce : Measurable coercePath := by
      apply Measurable.of_eval
      intro t
      exact (continuous_eval_const t).measurable
    have hShiftMeas (v : I) : Measurable (fun f : C(I, ℝ) => cyclicShift f v) := by
      apply measurable_pi_iff.mpr
      intro t
      dsimp [cyclicShift]
      let arg : C(I, ℝ) → I := fun f =>
        Set.projIcc 0 1 zero_le_one (Int.fract ((v : ℝ) + (t : ℝ)))
      have harg : Measurable arg := by
        exact continuous_projIcc.measurable.comp (measurable_fract.comp
          (measurable_const.add_const (t : ℝ)))
      exact (continuous_eval.measurable.comp (measurable_id.prodMk harg)).sub
        (continuous_eval_const v).measurable
    let νJ : Measure (↑J → ℝ) := P.map (fun ω => J.restrict (fun t => B ω t))
    have hFiber (v : I) : (P.map B).map (fun f => J.restrict (fun t => cyclicShift f v t)) = νJ := by
      have hShiftComp : Measurable (fun ω => cyclicShift (B ω) v) :=
        (hShiftMeas v).comp hB
      have hL : (P.map B).map (fun f => J.restrict (fun t => cyclicShift f v t)) =
          P.map (fun ω => J.restrict (fun t => cyclicShift (B ω) v t)) :=
        Measure.map_map (hRaw.comp (hShiftMeas v)) hB
      have hR : (P.map (fun ω => cyclicShift (B ω) v)).map rawRestr =
          P.map (fun ω => J.restrict (fun t => cyclicShift (B ω) v t)) := by
        simpa only [Function.comp_def] using
          (Measure.map_map hRaw hShiftComp :
            (P.map (fun ω => cyclicShift (B ω) v)).map rawRestr =
          P.map (rawRestr ∘ fun ω => cyclicShift (B ω) v))
      calc
        (P.map B).map (fun f => J.restrict (fun t => cyclicShift f v t)) =
            (P.map (fun ω t => cyclicShift (B ω) v t)).map
              (fun g => J.restrict g) := by
          exact hL.trans hR.symm
        _ = ((P.map B).map coercePath).map rawRestr := by rw [hFixed' v]
        _ = νJ := by
          dsimp [νJ]
          calc
            ((P.map B).map coercePath).map rawRestr =
                (P.map B).map (rawRestr ∘ coercePath) :=
              Measure.map_map hRaw hCoerce
            _ = P.map ((rawRestr ∘ coercePath) ∘ B) :=
              Measure.map_map (hRaw.comp hCoerce) hB
            _ = P.map (fun ω => J.restrict (fun t => B ω t)) := by rfl
    have hFiber' : ∀ v : I,
        (Q.map X).map (fun f => ΦJ (f, v)) = νJ := by
      intro v
      rw [hXlaw]
      exact hFiber v
    have hjoint := map_fiberwise_constLaw_prod hX hU.aemeasurable hInd ΦJ hΦJ νJ hFiber'
    have hΦQ : Measurable (fun z => (ΦJ (X z, U z), U z)) := by
      exact (hΦJ.comp ((hB.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_snd
    have hfirst : Q.map (fun z => ΦJ (X z, U z)) = νJ := by
      calc
        Q.map (fun z => ΦJ (X z, U z)) =
            (Q.map (fun z => (ΦJ (X z, U z), U z))).map Prod.fst := by
          symm
          calc
            (Q.map (fun z => (ΦJ (X z, U z), U z))).map Prod.fst =
                Q.map (fun z => Prod.fst (ΦJ (X z, U z), U z)) :=
              Measure.map_map measurable_fst
                hΦQ
            _ = Q.map (fun z => ΦJ (X z, U z)) := by rfl
        _ = (νJ.prod (volume : Measure I)).map Prod.fst := by rw [hjoint, hU.map_eq]
        _ = νJ := by rw [Measure.map_fst_prod]; simp
    have hYreplace : (fun z => J.restrict (fun t => Y z t)) =ᵐ[Q]
        (fun z => ΦJ (X z, U z)) := by
      filter_upwards [hYeq] with z hz
      funext t
      exact congrFun hz t
    calc
      Q.map (fun z => J.restrict (fun t => Y z t)) =
          Q.map (fun z => ΦJ (X z, U z)) := Measure.map_congr hYreplace
      _ = νJ := hfirst
      _ = Q.map (fun z => J.restrict (fun t => B z.1 t)) := by
        dsimp [νJ]
        calc
          P.map (fun ω => J.restrict (fun t => B ω t)) =
              (P.map B).map (rawRestr ∘ coercePath) :=
            (Measure.map_map (hRaw.comp hCoerce) hB).symm
          _ = (Q.map X).map (rawRestr ∘ coercePath) := by rw [hXlaw]
          _ = Q.map (fun z => J.restrict (fun t => B z.1 t)) := by
            exact Measure.map_map ((hRaw.comp hCoerce)) (hB.comp measurable_fst)
  have hYlaw := LISPowerLaw.Proofs.LawTransfer.continuousPath_map_eq_of_finDim_map_eq
    Y X hYm.aemeasurable hX hfd
  have hUsym : HasLaw (fun z => unitInterval.symm (U z)) (volume : Measure I) Q :=
    unitInterval.measurePreserving_symm.hasLaw.comp hU
  have hIndSym : IndepFun (fun z => unitInterval.symm (U z)) X Q :=
    hInd.symm.comp unitInterval.measurable_symm measurable_id
  have hRotLaw := map_pathDependent_rotate_uniform_image hX hUsym hIndSym
    firstArgmin LISPowerLaw.Brownian.measurable_firstArgmin
    (fun f => vervaat f) measurable_vervaat_raw
  have hpairEq : (fun z => (vervaat (Y z), firstArgmin (Y z))) =ᵐ[Q]
      (fun z => (vervaat (B z.1),
        LISPowerLaw.Proofs.Regularity.rotateUnitInterval
          (firstArgmin (B z.1)) (unitInterval.symm (U z)))) := by
    filter_upwards [hYeq, hEndQ, hMinQ] with z hy hend hmin
    have hyCont : Y z = cyclicShiftContinuous (B z.1) hend (U z) := by
      apply ContinuousMap.ext
      intro t
      rw [congrFun hy t, cyclicShiftContinuous_apply]
    rw [hyCont]
    rw [vervaat_cyclicShiftContinuous_eq hend hmin.1.1 hmin.1.2 hmin.2,
      firstArgmin_cyclicShiftContinuous_eq hend hmin.1.1 hmin.1.2 hmin.2,
      inverseRotateUnitInterval_eq_rotate_symm]
  have hswap : Measure.map Prod.swap
      ((volume : Measure I).prod (Q.map fun z => (vervaat (B z.1) : I → ℝ))) =
        (Q.map fun z => (vervaat (B z.1) : I → ℝ)).prod (volume : Measure I) :=
    Measure.prod_swap
  have hRotFun : Measurable (fun z : Ω × I =>
      (LISPowerLaw.Proofs.Regularity.rotateUnitInterval
        (firstArgmin (B z.1)) (unitInterval.symm z.2), vervaat (B z.1))) := by
    exact (continuous_projIcc.measurable.comp (measurable_fract.comp
      ((measurable_subtypeVal.comp
        (LISPowerLaw.Brownian.measurable_firstArgmin.comp (hB.comp measurable_fst))).add
        (measurable_subtypeVal.comp
          (unitInterval.measurable_symm.comp measurable_snd))))).prodMk
      (measurable_vervaat_raw.comp (hB.comp measurable_fst))
  have hYpair : Q.map (fun z => (vervaat (Y z), firstArgmin (Y z))) =
      (Q.map fun z => (vervaat (B z.1) : I → ℝ)).prod (volume : Measure I) := by
    rw [Measure.map_congr hpairEq]
    calc
      Q.map (fun z =>
          (vervaat (B z.1),
            LISPowerLaw.Proofs.Regularity.rotateUnitInterval
              (firstArgmin (B z.1)) (unitInterval.symm (U z)))) =
          Measure.map Prod.swap (Q.map (fun z =>
            (LISPowerLaw.Proofs.Regularity.rotateUnitInterval
              (firstArgmin (B z.1)) (unitInterval.symm (U z)), vervaat (B z.1)))) := by
        change Q.map (Prod.swap ∘ fun z =>
          (LISPowerLaw.Proofs.Regularity.rotateUnitInterval
            (firstArgmin (B z.1)) (unitInterval.symm (U z)), vervaat (B z.1))) = _
        exact (Measure.map_map measurable_swap hRotFun).symm
      _ = Measure.map Prod.swap
          ((volume : Measure I).prod (Q.map fun z => (vervaat (B z.1) : I → ℝ))) := by
        rw [hRotLaw]
      _ = _ := hswap
  have hpairMeas : Measurable (fun f : C(I, ℝ) => (vervaat f, firstArgmin f)) :=
    measurable_vervaat_raw.prodMk LISPowerLaw.Brownian.measurable_firstArgmin
  have hmapY : (Q.map Y).map (fun f => (vervaat f, firstArgmin f)) =
      Q.map (fun z => (vervaat (Y z), firstArgmin (Y z))) :=
    AEMeasurable.map_map_of_aemeasurable hpairMeas.aemeasurable hYm.aemeasurable
  have hmapX : (Q.map X).map (fun f => (vervaat f, firstArgmin f)) =
      Q.map (fun z => (vervaat (X z), firstArgmin (X z))) :=
    AEMeasurable.map_map_of_aemeasurable hpairMeas.aemeasurable hX
  have hVervMarg : Q.map (fun z => (vervaat (B z.1) : I → ℝ)) =
      P.map (fun ω => (vervaat (B ω) : I → ℝ)) := by
    calc
      Q.map (fun z => (vervaat (B z.1) : I → ℝ)) =
          (Q.map X).map (fun f => (vervaat f : I → ℝ)) := by
        symm
        exact AEMeasurable.map_map_of_aemeasurable measurable_vervaat_raw.aemeasurable hX
      _ = (P.map B).map (fun f => (vervaat f : I → ℝ)) := by rw [hXlaw]
      _ = P.map (fun ω => (vervaat (B ω) : I → ℝ)) := by
        exact Measure.map_map measurable_vervaat_raw hB
  have hVervMargP : P.map (fun ω => (vervaat (B ω) : I → ℝ)) =
      P.map (fun ω => (vervaat (B₀ ω) : I → ℝ)) := by
    apply Measure.map_congr
    filter_upwards [hBeq] with ω heq
    rw [heq]
  have hPairMargP : P.map (fun ω => (vervaat (B ω), firstArgmin (B ω))) =
      P.map (fun ω => (vervaat (B₀ ω), firstArgmin (B₀ ω))) := by
    apply Measure.map_congr
    filter_upwards [hBeq] with ω heq
    rw [heq]
  have hBmResult : P.map (fun ω => (vervaat (B ω), firstArgmin (B ω))) =
      (P.map fun ω => vervaat (B ω)).prod (volume : Measure I) := by
    calc
    P.map (fun ω => (vervaat (B ω), firstArgmin (B ω))) =
        (Q.map X).map (fun f => (vervaat f, firstArgmin f)) := by
      rw [hXlaw]
      exact (Measure.map_map hpairMeas hB).symm
    _ = (Q.map Y).map (fun f => (vervaat f, firstArgmin f)) := by rw [hYlaw]
    _ = Q.map (fun z => (vervaat (Y z), firstArgmin (Y z))) := hmapY
    _ = (Q.map fun z => (vervaat (B z.1) : I → ℝ)).prod (volume : Measure I) := hYpair
    _ = (P.map fun ω => (vervaat (B ω) : I → ℝ)).prod (volume : Measure I) := by
      rw [hVervMarg]
  calc
    P.map (fun ω => (vervaat (B₀ ω), firstArgmin (B₀ ω))) =
        P.map (fun ω => (vervaat (B ω), firstArgmin (B ω))) := hPairMargP.symm
    _ = (P.map fun ω => vervaat (B ω)).prod (volume : Measure I) := hBmResult
    _ = (P.map fun ω => vervaat (B₀ ω)).prod (volume : Measure I) := by
      rw [hVervMargP]

/-- The Brownian bridge's Vervaat path is independent of its first argmin. -/
theorem map_vervaat_firstArgmin_bridge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    P.map (fun ω => (vervaat (bridgePath W hcont ω), firstArgmin (bridgePath W hcont ω))) =
      (P.map fun ω => vervaat (bridgePath W hcont ω)).prod (volume : Measure I) := by
  have hB : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  exact map_vervaat_firstArgmin_of_invariant_process hB
    (LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont)
    (ae_bridgePath_firstArgmin_unique_interior hW hcont)
    (map_cyclicShift_bridge_raw_fixed hW hcont)

end LISPowerLaw.Proofs.BridgeDecomp

end
