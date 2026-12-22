module

public import LISPowerLaw.Proofs.BridgeLaw.BridgeMaximumDensity
public import LISPowerLaw.Proofs.BridgeLaw.UniformPathEvaluation
public import LISPowerLaw.Proofs.BridgeDecomp.RandomShift

/-! A uniformly shifted bridge turns its minimum depth into a path maximum. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

private instance countablyGenerated_continuousNNRealPathSubtype :
    MeasurableSpace.CountablyGenerated
      {g : ℝ≥0 → ℝ // Continuous g} := by
  let e : C(ℝ≥0, ℝ) ≃ᵐ {g : ℝ≥0 → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun ℝ≥0 ℝ
  have hC : MeasurableSpace.CountablyGenerated C(ℝ≥0, ℝ) := inferInstance
  have hcomap := MeasurableSpace.CountablyGenerated.comap e.symm
  rw [e.symm.measurableEmbedding.comap_eq] at hcomap
  exact hcomap

/-- A continuous Brownian process is a.e. measurable as a function-valued random variable. -/
theorem aemeasurable_continuous_brownian_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous (W · ω)) :
    AEMeasurable (fun ω => (⟨fun t => W t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P := by
  let X : Ω → ℝ≥0 → ℝ := fun ω t => W t ω
  have hXnull : NullMeasurable X P := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply nullMeasurable_generateFrom
    rintro s ⟨t, A, hA, rfl⟩
    exact (hW.toIsPreBrownianReal.aemeasurable t).nullMeasurable hA
  have hXae : AEMeasurable X P :=
    @NullMeasurable.aemeasurable_of_aerange Ω (ℝ≥0 → ℝ) inferInstance inferInstance
      P X {g | Continuous g} countablyGenerated_continuousNNRealPathSubtype hXnull (by
      filter_upwards [] with ω
      exact hcont ω)
  have hXT : AEMeasurable (fun ω => (⟨X ω, hcont ω⟩ : {g : ℝ≥0 → ℝ // Continuous g})) P :=
    hXae.subtype_mk (s := {g | Continuous g}) (hfs := fun ω => hcont ω)
  let e : C(ℝ≥0, ℝ) ≃ᵐ {g : ℝ≥0 → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun ℝ≥0 ℝ
  have heq : (fun ω => e.symm (⟨X ω, hcont ω⟩ : {g : ℝ≥0 → ℝ // Continuous g})) =
      (fun ω => (⟨fun t => W t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← heq]
  exact e.symm.measurable.comp_aemeasurable hXT

/-- On a product probability space the Brownian process pulled back from the first coordinate is
independent of the second coordinate. -/
theorem indepFun_brownian_fst_snd_prod
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous (W · ω)) :
    IndepFun (fun z : Ω × Ξ => fun t => W t z.1) Prod.snd (P.prod Q) := by
  have hPath := aemeasurable_continuous_brownian_process hW hcont
  have hcoerce : Measurable (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ)) := by
    apply Measurable.of_eval
    intro t
    exact (continuous_eval_const t).measurable
  have hproc : AEMeasurable (fun ω : Ω => fun t : ℝ≥0 => W t ω) P := by
    convert hcoerce.comp_aemeasurable hPath using 1
    funext ω t
    rfl
  have hind : IndepFun
      (fun z : Ω × Ξ => (fun ω : Ω => fun t : ℝ≥0 => W t ω) z.1)
      (fun z : Ω × Ξ => id z.2) (P.prod Q) := by
    exact indepFun_prod₀ (μ := P) (ν := Q) hproc
      (measurable_id.aemeasurable : AEMeasurable id Q)
  change IndepFun (fun z : Ω × Ξ => fun t => W t z.1) Prod.snd (P.prod Q)
  exact hind

noncomputable def pathMinimum (f : C(I, ℝ)) : ℝ := -pathMaximum (-f)

theorem pathMinimum_le (f : C(I, ℝ)) (t : I) : pathMinimum f ≤ f t := by
  have h := le_pathMaximum (-f) t
  have hn := neg_le_neg h
  simpa [pathMinimum] using hn

/-- The frozen first argmin realizes the path minimum. -/
theorem pathMinimum_eq_firstArgmin (f : C(I, ℝ)) :
    pathMinimum f = f (firstArgmin f) := by
  have hmin := LISPowerLaw.Proofs.BridgeLaw.firstArgmin_spec
    f (pathMaximumPoint (-f))
  have hmax : pathMaximum (-f) = -f (pathMaximumPoint (-f)) := rfl
  have hpoint : pathMinimum f = f (pathMaximumPoint (-f)) := by
    simp [pathMinimum, hmax]
  rw [hpoint]
  have hle := pathMinimum_le f (firstArgmin f)
  rw [hpoint] at hle
  exact le_antisymm hle hmin

private theorem rotateUnitInterval_rightInverse (v s : I) (hs : (s : ℝ) < 1) :
    LISPowerLaw.Proofs.Regularity.rotateUnitInterval v
      (LISPowerLaw.Proofs.Regularity.rotateUnitInterval (unitInterval.symm v) s) = s := by
  have hcut : LISPowerLaw.Proofs.Regularity.rotateUnitInterval v (unitInterval.symm v) = 0 := by
    apply Subtype.ext
    simp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval, unitInterval.coe_symm_eq]
  have hzero : LISPowerLaw.Proofs.Regularity.rotateUnitInterval 0 s = s := by
    apply Subtype.ext
    dsimp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
    simp only [zero_add]
    rw [Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
    exact Int.fract_eq_self.mpr ⟨s.property.1, hs⟩
  rw [← LISPowerLaw.Proofs.BridgeDecomp.rotateUnitInterval_compose, hcut, hzero]

/-- The maximum of the negative shifted path is the value at the cut minus the original minimum.
The endpoint case uses the bridge loop condition. -/
theorem pathMaximum_neg_cyclicShiftContinuous
    (f : C(I, ℝ)) (hend : f 0 = f 1) (v : I) :
    pathMaximum (-(LISPowerLaw.Proofs.BridgeDecomp.cyclicShiftContinuous f hend v)) =
      f v - pathMinimum f := by
  let g := LISPowerLaw.Proofs.BridgeDecomp.cyclicShiftContinuous f hend v
  apply le_antisymm
  · have hbound : ∀ t : I, -g t ≤ f v - pathMinimum f := by
      intro t
      have hmin := pathMinimum_le f
        (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t)
      rw [LISPowerLaw.Proofs.BridgeDecomp.cyclicShiftContinuous_apply,
        LISPowerLaw.Proofs.BridgeDecomp.cyclicShift_eq_cyclicPoint_eval hend,
        LISPowerLaw.Proofs.BridgeLaw.cyclicPoint_eval_eq_rotate hend]
      linarith
    simpa [pathMaximum] using hbound (pathMaximumPoint (-g))
  · let m := pathMaximumPoint (-f)
    let s : I := if m = 1 then 0 else m
    have hs : (s : ℝ) < 1 := by
      by_cases hm : m = 1
      · simp [s, hm]
      · rcases lt_or_eq_of_le m.property.2 with hlt | heq
        · simpa [s, hm] using hlt
        · exfalso
          exact hm (Subtype.ext heq)
    have hfm : f m = pathMinimum f := by
      simp [pathMinimum, pathMaximum, m]
    have hfs : f s = pathMinimum f := by
      by_cases hm : m = 1
      · have hsm : s = 0 := by simp [s, hm]
        rw [hsm]
        calc
          f 0 = f 1 := hend
          _ = f m := by rw [hm]
          _ = pathMinimum f := hfm
      · have hsm : s = m := by simp [s, hm]
        rw [hsm]
        exact hfm
    let t := LISPowerLaw.Proofs.Regularity.rotateUnitInterval (unitInterval.symm v) s
    have hrot := rotateUnitInterval_rightInverse v s hs
    have hfs' : f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) = f s := by
      calc
        f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) =
            f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t) :=
          LISPowerLaw.Proofs.BridgeLaw.cyclicPoint_eval_eq_rotate hend v t
        _ = f s := by rw [hrot]
    have hval : -(g t) = f v - pathMinimum f := by
      dsimp [g, LISPowerLaw.Proofs.BridgeDecomp.cyclicShiftContinuous]
      rw [hfs', hfs]
      ring
    rw [← hval]
    exact le_pathMaximum (-g) t

/-- Pulling a Brownian motion back along a probability-product projection preserves its Brownian
law and path continuity. -/
theorem isBrownianReal_fst_prod
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    IsBrownianReal (fun (t : ℝ≥0) (z : Ω × Ξ) => W t z.1) (P.prod Q) := by
  let π : Ω × Ξ → Ω := Prod.fst
  have hπ : HasLaw π P (P.prod Q) :=
    (MeasureTheory.measurePreserving_fst (μ := P) (ν := Q)).hasLaw
  refine ⟨?_, ?_⟩
  · refine ⟨?_⟩
    intro J
    exact (hW.toIsPreBrownianReal.hasLaw J).comp hπ
  · have hcont :=
      (MeasureTheory.measurePreserving_fst (μ := P) (ν := Q)).quasiMeasurePreserving.ae hW.cont
    filter_upwards [hcont] with z hz
    exact hz

/-- The minimum-centered value of a Brownian bridge at an independent uniform time has the same
law as the maximum of its negative. This is the measurable consequence of the random cyclic-shift
invariance proved in `BridgeDecomp.RandomShift`. -/
theorem hasLaw_bridgeMinimumCentered_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    (V : Ω → I) (hV : HasLaw V (volume : Measure I) P)
    (hWV : IndepFun (fun ω t => W t ω) V P) :
    HasLaw (fun ω => bridgePath W hcont ω (V ω) -
      pathMinimum (bridgePath W hcont ω))
      ((volume : Measure ℝ).withDensity fun a =>
        ENNReal.ofReal (Set.indicator (Set.Ici 0)
          (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) P := by
  let B : Ω → C(I, ℝ) := fun ω => bridgePath W hcont ω
  obtain ⟨X, hXm, hXeq⟩ :=
    LISPowerLaw.Proofs.BridgeDecomp.exists_measurable_randomCyclicShift_bridgePath_version
      hW hcont V hV
  let Z : Ω → I → ℝ := fun ω t =>
    LISPowerLaw.Proofs.BridgeDecomp.cyclicShift (B ω) (V ω) t
  have hZeq : Z =ᵐ[P] fun ω t => X ω t := by
    filter_upwards [hXeq] with ω hω
    exact funext fun t => (hω t).symm
  have hXraw : Measurable fun ω => (X ω : I → ℝ) := by
    apply Measurable.of_eval
    intro t
    exact (continuous_eval_const t).measurable.comp hXm
  have hZ : AEMeasurable Z P := by
    exact hXraw.aemeasurable.congr hZeq.symm
  have hB : AEMeasurable B P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hpair : AEMeasurable (fun ω => (Z ω, V ω)) P := hZ.prodMk hV.aemeasurable
  have hjoint := LISPowerLaw.Proofs.BridgeDecomp.map_cyclicShift_bridge
    hW hcont V hV hWV
  have hrawLaw : P.map Z = P.map (fun ω => (B ω : I → ℝ)) := by
    calc
      P.map Z = Measure.map Prod.fst (P.map fun ω => (Z ω, V ω)) := by
        symm
        exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair
      _ = Measure.map Prod.fst
          ((P.map fun ω => (B ω : I → ℝ)).prod (volume : Measure I)) := by rw [hjoint]
      _ = P.map fun ω => (B ω : I → ℝ) := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hXRawLaw : P.map (fun ω => (X ω : I → ℝ)) = P.map (fun ω => (B ω : I → ℝ)) := by
    calc
      P.map (fun ω => (X ω : I → ℝ)) = P.map Z := Measure.map_congr hZeq.symm
      _ = P.map fun ω => (B ω : I → ℝ) := hrawLaw
  have hPathLaw : P.map X = P.map B :=
    LISPowerLaw.Proofs.Regularity.map_eq_of_raw_path_map_eq hXm.aemeasurable hB hXRawLaw
  have hmax : HasLaw (fun ω => pathMaximum (-B ω))
      ((volume : Measure ℝ).withDensity fun a =>
        ENNReal.ofReal (Set.indicator (Set.Ici 0)
          (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) P :=
    hasLaw_negBridgeMaximum hW hcont
  let F : C(I, ℝ) → ℝ := fun f => pathMaximum (-f)
  have hF : Measurable F :=
    continuous_pathMaximum.measurable.comp continuous_neg.measurable
  have hmaxMap : P.map (fun ω => pathMaximum (-X ω)) = P.map (fun ω => pathMaximum (-B ω)) := by
    calc
      P.map (fun ω => pathMaximum (-X ω)) = (P.map X).map F := by
        symm
        exact AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hXm.aemeasurable
      _ = (P.map B).map F := by rw [hPathLaw]
      _ = P.map (fun ω => pathMaximum (-B ω)) :=
        AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hB
  have hshift : ∀ᵐ ω ∂P, pathMaximum (-X ω) =
      B ω (V ω) - pathMinimum (B ω) := by
    filter_upwards [hXeq,
      LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont] with ω hω hend
    have hcontEq : X ω =
        LISPowerLaw.Proofs.BridgeDecomp.cyclicShiftContinuous (B ω) hend (V ω) := by
      apply ContinuousMap.ext
      intro t
      rw [hω t,
        LISPowerLaw.Proofs.BridgeDecomp.cyclicShiftContinuous_apply]
    rw [hcontEq]
    exact pathMaximum_neg_cyclicShiftContinuous (B ω) hend (V ω)
  have htargetAEM : AEMeasurable
      (fun ω => B ω (V ω) - pathMinimum (B ω)) P := by
    have hmin : Measurable pathMinimum := by
      change Measurable (fun f : C(I, ℝ) => -pathMaximum (-f))
      exact continuous_neg.measurable.comp
        (continuous_pathMaximum.measurable.comp continuous_neg.measurable)
    exact (continuous_eval.measurable.comp_aemeasurable (hB.prodMk hV.aemeasurable)).sub
      (hmin.comp_aemeasurable hB)
  refine ⟨htargetAEM, ?_⟩
  have hshift' : (fun ω => B ω (V ω) - pathMinimum (B ω)) =ᵐ[P]
      fun ω => pathMaximum (-X ω) := hshift.mono fun _ h => h.symm
  have heqMap : P.map (fun ω => B ω (V ω) - pathMinimum (B ω)) =
      P.map (fun ω => pathMaximum (-X ω)) := Measure.map_congr hshift'
  rw [heqMap, hmaxMap]
  exact hmax.map_eq
end LISPowerLaw.Proofs.BridgeLaw

end
