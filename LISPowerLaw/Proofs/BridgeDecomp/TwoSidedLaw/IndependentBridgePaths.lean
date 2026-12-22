module

public import Mathlib
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TwoSidedAssembly


@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp
/-- Three independent random elements have their nested product law. -/
theorem map_iIndepFinThree_eq_prod
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin 3 → Ω → α) (hX : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) :
    P.map (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) =
      (P.map (X 0)).prod ((P.map (X 1)).prod (P.map (X 2))) := by
  let μ : Fin 3 → Measure α := fun i => P.map (X i)
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => α) 0
  let e₂ := (MeasurableEquiv.refl α).prodCongr
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => α))
  let μr : Fin 2 → Measure α := fun j => μ (Fin.succAbove 0 j)
  have hπ : P.map (fun ω i => X i ω) = Measure.pi μ :=
    hind.map_fun_eq_pi_map hX
  have hfirst := (measurePreserving_piFinSuccAbove μ (0 : Fin 3)).map_eq
  have hsecond := (measurePreserving_piFinTwo μr).map_eq
  have hrestprod :
      ((μ 0).prod (Measure.pi μr)).map e₂ =
        (μ 0).prod ((μr 0).prod (μr 1)) := by
    change Measure.map (Prod.map id (MeasurableEquiv.piFinTwo
      (fun _ : Fin 2 => α))) ((μ 0).prod (Measure.pi μr)) = _
    rw [← Measure.map_prod_map (μ 0) (Measure.pi μr) measurable_id
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => α)).measurable]
    simp only [Measure.map_id]
    exact congrArg (fun ν : Measure (α × α) => (μ 0).prod ν) hsecond
  have hcomp : (fun v : Fin 3 → α => (v 0, (v 1, v 2))) = e₂ ∘ e₁ := by
    funext v
    dsimp [e₁, e₂]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change (Fin.tail v) 0 = v 1
        rfl
      · change (Fin.tail v) 1 = v 2
        rfl
  have hprod :
      (Measure.pi μ).map (fun v => (v 0, (v 1, v 2))) =
        (μ 0).prod ((μ 1).prod (μ 2)) := by
    calc
      (Measure.pi μ).map (fun v => (v 0, (v 1, v 2))) =
          (Measure.pi μ).map (e₂ ∘ e₁) := by rw [hcomp]
      _ = ((Measure.pi μ).map e₁).map e₂ :=
        (Measure.map_map e₂.measurable e₁.measurable).symm
      _ = ((μ 0).prod (Measure.pi μr)).map e₂ := by rw [hfirst]
      _ = (μ 0).prod ((μr 0).prod (μr 1)) := hrestprod
      _ = (μ 0).prod ((μ 1).prod (μ 2)) := by simp [μr, Fin.succAbove]
  let f : Ω → (Fin 3 → α) := fun ω i => X i ω
  let g : (Fin 3 → α) → α × (α × α) := fun v => (v 0, (v 1, v 2))
  have hf : AEMeasurable f P := aemeasurable_pi_iff.mpr hX
  have hg : Measurable g :=
    (measurable_pi_apply (0 : Fin 3)).prodMk
      ((measurable_pi_apply (1 : Fin 3)).prodMk
        (measurable_pi_apply (2 : Fin 3)))
  have hcompose : (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) = g ∘ f := by
    funext ω
    rfl
  calc
    P.map (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) = P.map (g ∘ f) := by rw [hcompose]
    _ = (P.map f).map g := (hg.aemeasurable.map_map_of_aemeasurable hf).symm
    _ = (Measure.pi μ).map g := by rw [hπ]
    _ = (Measure.pi μ).map (fun v => (v 0, (v 1, v 2))) := rfl
    _ = (μ 0).prod ((μ 1).prod (μ 2)) := hprod
    _ = (P.map (X 0)).prod ((P.map (X 1)).prod (P.map (X 2))) := rfl
/-- The bridge path from the first process remains independent of the two unit-interval paths
from the other processes. -/
theorem map_bridgeAndTwoUnitPaths_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (W i) P)
    (hcont : ∀ i ω, Continuous fun t => W i t ω)
    (hind : iIndepFun (fun i ω t => W i t ω) P) :
    let X : Fin 3 → Ω → C(I, ℝ) := fun i ω =>
      if i = 0 then bridgePath (W i) (hcont i) ω
      else unitIntervalPath (fun t => W i t ω) (hcont i ω)
    P.map (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) =
      (P.map (X 0)).prod ((P.map (X 1)).prod (P.map (X 2))) := by
  dsimp only
  let Xproc : Fin 3 → Ω → (ℝ≥0 → ℝ) := fun i ω t => W i t ω
  let Y : Fin 3 → Ω → C(I, ℝ) := fun i ω =>
    if i = 0 then bridgePath (W i) (hcont i) ω
    else unitIntervalPath (fun t => W i t ω) (hcont i ω)
  have hproc : iIndepFun Xproc P := hind
  have hle : ∀ i,
      MeasurableSpace.comap (Y i) (inferInstance : MeasurableSpace C(I, ℝ)) ≤
        MeasurableSpace.comap (Xproc i)
          (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := by
    intro i
    let m : MeasurableSpace Ω := MeasurableSpace.comap (Xproc i)
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))
    have hYm : @Measurable Ω C(I, ℝ) m _ (Y i) := by
      apply measurable_iff_comap_le.mpr
      change MeasurableSpace.comap (Y i) _ ≤ MeasurableSpace.comap (Xproc i) _
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      apply iSup_le
      intro t
      let evalPath : (ℝ≥0 → ℝ) → ℝ := fun w =>
        if i = 0 then w ((t : ℝ).toNNReal) - (t : ℝ) * w 1
        else w ((t : ℝ).toNNReal)
      have hevalMeas : Measurable evalPath := by
        dsimp [evalPath]
        split_ifs <;> fun_prop
      have heq : (fun ω => (Y i ω) t) = evalPath ∘ Xproc i := by
        funext ω
        by_cases hi : i = 0
        · subst i
          rfl
        · simp [Y, evalPath, hi, unitIntervalPath, Xproc]
      rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp, Function.comp_def]
      rw [heq]
      have hEvalComp :
          MeasurableSpace.comap (evalPath ∘ Xproc i) inferInstance ≤
            MeasurableSpace.comap (Xproc i)
              (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) :=
        MeasurableSpace.comap_le_comap_of_eq_comp evalPath hevalMeas rfl
      simpa [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
        Function.comp_def] using hEvalComp
    exact hYm.comap_le
  have hYind : iIndepFun Y P := by
    have hcoord := (iIndepFun_iff_iIndep _ Xproc P).mp hproc
    exact (iIndepFun_iff_iIndep _ Y P).mpr (iIndep_of_iIndep_of_le hcoord hle)
  have hYmeas : ∀ i, AEMeasurable (Y i) P := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [Y] using
        LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath (hB 0) (hcont 0)
    · have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
      rcases hi' with rfl | rfl
      · simpa [Y] using aemeasurable_unitIntervalPath (hB 1) (hcont 1)
      · simpa [Y] using aemeasurable_unitIntervalPath (hB 2) (hcont 2)
  simpa [Y] using map_iIndepFinThree_eq_prod Y hYmeas hYind

/-- Brownian motions have the same continuous path law on the unit interval, even when defined on
different probability spaces. -/
theorem unitIntervalPath_law_eq_of_brownian
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω → ℝ) (W' : ℝ≥0 → Ω' → ℝ)
    (hW : IsBrownianReal W P) (hW' : IsBrownianReal W' P')
    (hcont : ∀ ω, Continuous fun t => W t ω)
    (hcont' : ∀ ω', Continuous fun t => W' t ω') :
    P.map (fun ω => unitIntervalPath (fun t => W t ω) (hcont ω)) =
      P'.map (fun ω' => unitIntervalPath (fun t => W' t ω') (hcont' ω')) := by
  let X : Ω → C(I, ℝ) := fun ω => unitIntervalPath (fun t => W t ω) (hcont ω)
  let Y : Ω' → C(I, ℝ) := fun ω' => unitIntervalPath (fun t => W' t ω') (hcont' ω')
  have hX : AEMeasurable X P := aemeasurable_unitIntervalPath hW hcont
  have hY : AEMeasurable Y P' := aemeasurable_unitIntervalPath hW' hcont'
  apply LISPowerLaw.Proofs.LawTransfer.continuousPath_map_eq_of_finDim_map_eq X Y hX hY
  intro J
  let τ : J → ℝ≥0 := fun t => ((t : I) : ℝ).toNNReal
  let K : Finset ℝ≥0 := Finset.univ.image τ
  let kt : ∀ t : J, (↑K : Type) := fun t =>
    ⟨τ t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  let L : (↑K → ℝ) → (↑J → ℝ) := fun z t => z (kt t)
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro t
    exact measurable_pi_apply (kt t)
  let U : Ω → (↑K → ℝ) := fun ω => K.restrict (W · ω)
  let U' : Ω' → (↑K → ℝ) := fun ω' => K.restrict (W' · ω')
  have hU : AEMeasurable U P := aemeasurable_pi_iff.mpr fun t =>
    hW.toIsPreBrownianReal.aemeasurable t
  have hU' : AEMeasurable U' P' := aemeasurable_pi_iff.mpr fun t =>
    hW'.toIsPreBrownianReal.aemeasurable t
  have hfd := LISPowerLaw.Proofs.LawTransfer.brownian_finiteDim_map_eq W W' hW hW' K
  have hXeq : (fun ω => J.restrict (fun t => X ω t)) = L ∘ U := by
    funext ω t
    rfl
  have hYeq : (fun ω' => J.restrict (fun t => Y ω' t)) = L ∘ U' := by
    funext ω' t
    rfl
  rw [hXeq, hYeq]
  calc
    P.map (L ∘ U) = (P.map U).map L :=
      (hL.aemeasurable.map_map_of_aemeasurable hU).symm
    _ = (P'.map U').map L :=
      congrArg (fun ν : Measure (↑K → ℝ) => Measure.map L ν) hfd
    _ = P'.map (L ∘ U') := hL.aemeasurable.map_map_of_aemeasurable hU'

/-- The independent mixed path law can be represented by independent copies of one canonical
Brownian motion law on the last two coordinates. -/
theorem map_bridgeAndTwoUnitPaths_eq_canonical_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (W i) P)
    (hcont : ∀ i ω, Continuous fun t => W i t ω)
    (hind : iIndepFun (fun i ω t => W i t ω) P) :
    let X : Fin 3 → Ω → C(I, ℝ) := fun i ω =>
      if i = 0 then bridgePath (W i) (hcont i) ω
      else unitIntervalPath (fun t => W i t ω) (hcont i ω)
    P.map (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) =
      (P.map fun ω => bridgePath (W 0) (hcont 0) ω).prod
        ((P.map fun ω => unitIntervalPath (fun t => W 0 t ω) (hcont 0 ω)).prod
          (P.map fun ω => unitIntervalPath (fun t => W 0 t ω) (hcont 0 ω))) := by
  dsimp only
  let X : Fin 3 → Ω → C(I, ℝ) := fun i ω =>
    if i = 0 then bridgePath (W i) (hcont i) ω
    else unitIntervalPath (fun t => W i t ω) (hcont i ω)
  have hmix := map_bridgeAndTwoUnitPaths_eq_prod W hB hcont hind
  have h1 := unitIntervalPath_law_eq_of_brownian (W 1) (W 0) (hB 1) (hB 0)
    (hcont 1) (hcont 0)
  have h2 := unitIntervalPath_law_eq_of_brownian (W 2) (W 0) (hB 2) (hB 0)
    (hcont 2) (hcont 0)
  have hprod := congrArg₂ (fun μ ν : Measure C(I, ℝ) => μ.prod ν) h1 h2
  have houter := congrArg (fun ν : Measure (C(I, ℝ) × C(I, ℝ)) =>
    (P.map fun ω => bridgePath (W 0) (hcont 0) ω).prod ν) hprod
  simpa [X] using hmix.trans houter

/-- Integral transfer for any measurable observable of the bridge and the two independent
unit-interval Brownian paths. -/
theorem lintegral_bridgeAndTwoUnitPaths_eq_canonical_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (W i) P)
    (hcont : ∀ i ω, Continuous fun t => W i t ω)
    (hind : iIndepFun (fun i ω t => W i t ω) P)
    (G : C(I, ℝ) × (C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hG : Measurable G) :
    let X : Fin 3 → Ω → C(I, ℝ) := fun i ω =>
      if i = 0 then bridgePath (W i) (hcont i) ω
      else unitIntervalPath (fun t => W i t ω) (hcont i ω)
    ∫⁻ ω, G (X 0 ω, (X 1 ω, X 2 ω)) ∂P =
      ∫⁻ z, G z ∂((P.map fun ω => bridgePath (W 0) (hcont 0) ω).prod
        ((P.map fun ω => unitIntervalPath (fun t => W 0 t ω) (hcont 0 ω)).prod
          (P.map fun ω => unitIntervalPath (fun t => W 0 t ω) (hcont 0 ω)))) := by
  dsimp only
  let X : Fin 3 → Ω → C(I, ℝ) := fun i ω =>
    if i = 0 then bridgePath (W i) (hcont i) ω
    else unitIntervalPath (fun t => W i t ω) (hcont i ω)
  change ∫⁻ ω, G (X 0 ω, (X 1 ω, X 2 ω)) ∂P = _
  have hX : AEMeasurable (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) P := by
    simpa [X] using
      (LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath (hB 0) (hcont 0)).prodMk
      ((aemeasurable_unitIntervalPath (hB 1) (hcont 1)).prodMk
        (aemeasurable_unitIntervalPath (hB 2) (hcont 2)))
  calc
    ∫⁻ ω, G (X 0 ω, (X 1 ω, X 2 ω)) ∂P =
        ∫⁻ z, G z ∂P.map (fun ω => (X 0 ω, (X 1 ω, X 2 ω))) := by
          rw [lintegral_map' hG.aemeasurable hX]
    _ = ∫⁻ z, G z ∂((P.map fun ω => bridgePath (W 0) (hcont 0) ω).prod
        ((P.map fun ω => unitIntervalPath (fun t => W 0 t ω) (hcont 0 ω)).prod
          (P.map fun ω => unitIntervalPath (fun t => W 0 t ω) (hcont 0 ω)))) := by
            exact congrArg (fun μ : Measure (C(I, ℝ) × (C(I, ℝ) × C(I, ℝ))) =>
              ∫⁻ z, G z ∂μ) (map_bridgeAndTwoUnitPaths_eq_canonical_prod W hB hcont hind)

/-- If a continuous half-line path hits the barrier before time one, its first hit computed on
the unit-interval restriction is the same time. -/
theorem fwdHit_unitIntervalPath_eq_hitBelow {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (y : ℝ) (hHit : {s : ℝ≥0 | w s ≤ -y}.Nonempty)
    (hτ : (hitBelow w y : ℝ) < 1) :
    fwdHit (unitIntervalPath w hw) y =
      ⟨(hitBelow w y : ℝ), NNReal.coe_nonneg _, le_of_lt hτ⟩ := by
  let f := unitIntervalPath w hw
  have hclosed : IsClosed {s : ℝ≥0 | w s ≤ -y} :=
    isClosed_Iic.preimage hw
  have hhit : w (hitBelow w y) ≤ -y := by
    change w (sInf {s : ℝ≥0 | w s ≤ -y}) ≤ -y
    exact hclosed.csInf_mem hHit ⟨0, fun _ _ => bot_le⟩
  let τI : I := ⟨(hitBelow w y : ℝ), NNReal.coe_nonneg _, le_of_lt hτ⟩
  have hτhit : f τI ≤ -y := by
    simpa [f, unitIntervalPath, τI] using hhit
  have htimeSetClosed : IsClosed {t : I | f t ≤ -y} :=
    isClosed_Iic.preimage f.continuous
  have htimeSetNonempty : {t : I | f t ≤ -y}.Nonempty := ⟨τI, hτhit⟩
  have hfirsthit : f (fwdHit f y) ≤ -y := by
    have hmem := htimeSetClosed.csInf_mem htimeSetNonempty ⟨0, fun _ _ => bot_le⟩
    simpa [fwdHit] using hmem
  have hrawfirst : w ((fwdHit f y : ℝ).toNNReal) ≤ -y := by
    simpa [f, unitIntervalPath] using hfirsthit
  let ρ : ℝ≥0 := ⟨(fwdHit f y : ℝ), (fwdHit f y).property.1⟩
  have hto : (fwdHit f y : ℝ).toNNReal = ρ := by
    apply NNReal.coe_injective
    rw [Real.toNNReal_of_nonneg (fwdHit f y).property.1]
    rfl
  rw [hto] at hrawfirst
  apply Subtype.ext
  apply le_antisymm
  · exact_mod_cast fwdHit_le_of_mem hτhit
  · have h₂ : hitBelow w y ≤ ρ := by
      simpa [hitBelow, ρ] using csInf_le (show BddBelow {s : ℝ≥0 | w s ≤ -y} from
        ⟨0, fun _ _ => bot_le⟩) hrawfirst
    exact_mod_cast h₂

/-- On a path that hits the barrier by time one, stopping the half-line path is the same as the
forward stopped piece of its unit-interval restriction. -/
theorem fwdPiece_unitIntervalPath_eq_stopBelow {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (y : ℝ) (hHit : {s : ℝ≥0 | w s ≤ -y}.Nonempty)
    (hτ : (hitBelow w y : ℝ) < 1) :
    fwdPiece (unitIntervalPath w hw) y = stopBelow w y := by
  funext s
  have htime := fwdHit_unitIntervalPath_eq_hitBelow hw y hHit hτ
  have htimeReal : (fwdHit (unitIntervalPath w hw) y : ℝ) =
      (hitBelow w y : ℝ) := congrArg Subtype.val htime
  dsimp [fwdPiece, stopBelow]
  rw [htimeReal]
  simp only [unitIntervalPath, ContinuousMap.coe_mk]
  have hmin : min (s : ℝ) (hitBelow w y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_min (NNReal.coe_nonneg s) (NNReal.coe_nonneg _)
    · exact (min_le_right _ _).trans (le_of_lt hτ)
  rw [Set.projIcc_of_mem zero_le_one hmin]
  have hminCast : (min (s : ℝ) (hitBelow w y : ℝ)).toNNReal =
      min s (hitBelow w y) := by
    by_cases hsτ : s ≤ hitBelow w y
    · rw [min_eq_left hsτ, min_eq_left (by exact_mod_cast hsτ)]
      exact Real.toNNReal_of_nonneg (NNReal.coe_nonneg s)
    · have hτs : hitBelow w y ≤ s := le_of_not_ge hsτ
      rw [min_eq_right hτs, min_eq_right (by exact_mod_cast hτs)]
      exact Real.toNNReal_of_nonneg (NNReal.coe_nonneg (hitBelow w y))
  rw [hminCast]

end LISPowerLaw.Proofs.BridgeDecomp

end
