module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelMeasure
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.Export

/-! Apply the fixed-level two-sided bridge identity as an equality of measures. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Coordinatewise a.e.-measurability and continuous paths give an a.e.-measurable
continuous-map-valued process on any locally compact, second-countable domain. -/
instance countablyGenerated_continuousPathSubtype_locallyCompact
    {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K] :
    MeasurableSpace.CountablyGenerated {g : K → ℝ // Continuous g} := by
  let e : C(K, ℝ) ≃ᵐ {g : K → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun K ℝ
  have hC : MeasurableSpace.CountablyGenerated C(K, ℝ) := inferInstance
  have hcomap := MeasurableSpace.CountablyGenerated.comap e.symm
  rw [e.symm.measurableEmbedding.comap_eq] at hcomap
  exact hcomap

set_option linter.style.haveILetI false in
theorem aemeasurable_continuous_path_locallyCompact
    {Ω K : Type*} [MeasurableSpace Ω]
    [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K]
    {P : Measure Ω} {X : Ω → K → ℝ}
    (hX : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (hcont : ∀ ω, Continuous (X ω)) :
    AEMeasurable (fun ω => (⟨X ω, hcont ω⟩ : C(K, ℝ))) P := by
  let e : C(K, ℝ) ≃ᵐ {g : K → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun K ℝ
  have hXnull : NullMeasurable X P := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply nullMeasurable_generateFrom
    rintro s ⟨t, A, hA, rfl⟩
    exact (hX t).nullMeasurable hA
  have hXae : AEMeasurable X P := by
    haveI : MeasurableSpace.CountablyGenerated {g : K → ℝ // Continuous g} :=
      countablyGenerated_continuousPathSubtype_locallyCompact
    exact hXnull.aemeasurable_of_aerange (t := {g | Continuous g}) (by
      filter_upwards [] with ω
      exact hcont ω)
  let XT : Ω → {g : K → ℝ // Continuous g} := fun ω => ⟨X ω, hcont ω⟩
  have hXT : AEMeasurable XT P := hXae.subtype_mk
    (s := {g | Continuous g}) (hfs := fun ω => hcont ω)
  have heq : (fun ω => e.symm (XT ω)) =
      (fun ω => (⟨X ω, hcont ω⟩ : C(K, ℝ))) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← heq]
  exact e.symm.measurable.comp_aemeasurable hXT

/-- The Brownian first-hit level is a.e. measurable by viewing the continuous trajectory as a
random variable in the locally compact path space. -/
theorem aemeasurable_hitBelow_brownian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (y : ℝ) :
    AEMeasurable (fun ω => LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω) y) P := by
  have hpath : AEMeasurable
      (fun ω => (⟨fun t => W t ω, hcont ω⟩ : C(ℝ≥0, ℝ))) P := by
    apply aemeasurable_continuous_path_locallyCompact
    intro t
    exact hB.toIsPreBrownianReal.aemeasurable t
  have hcomp :=
    (LISPowerLaw.Proofs.BridgeDecomp.measurable_hitBelow y).comp_aemeasurable hpath
  change AEMeasurable (fun ω =>
    LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W t ω) y) P
  exact hcomp

noncomputable def bridgeLevelEvent {Ω : Type*}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : ∀ i ω, Continuous fun t => W i t ω)
    (y : ℝ) : Set Ω := {ω |
  LISPowerLaw.Proofs.BridgeDecomp.fwdHit
    (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y <
  LISPowerLaw.Proofs.BridgeDecomp.bwdHit
    (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y}

noncomputable def bridgeLevelPieces {Ω : Type*}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : ∀ i ω, Continuous fun t => W i t ω)
    (y : ℝ) (ω : Ω) : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) :=
  (LISPowerLaw.Proofs.BridgeDecomp.fwdPiece
      (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y,
    LISPowerLaw.Proofs.BridgeDecomp.bwdPiece
      (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y,
    LISPowerLaw.Proofs.BridgeDecomp.midPiece
      (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y)

noncomputable def bridgeLevelStoppedPieces {Ω : Type*}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (hW : ∀ i ω, Continuous fun t => W i t ω)
    (y : ℝ) (ω : Ω) : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) :=
  (LISPowerLaw.Proofs.BridgeDecomp.stopBelow (fun t => W 1 t ω) y,
    LISPowerLaw.Proofs.BridgeDecomp.stopBelow (fun t => W 2 t ω) y,
    (LISPowerLaw.bridgePath (W 0) (hW 0) ω : I → ℝ))

noncomputable def bridgeLevelDensity {Ω : Type*}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ) (y : ℝ) (ω : Ω) : ℝ≥0∞ :=
  let r : ℝ := ((LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W 1 t ω) y +
    LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ)
  if r < 1 then ENNReal.ofReal ((1 - r) ^ (-(1 / 2 : ℝ))) else 0

/-- The density in the bridge decomposition is a.e. measurable: the two first-hit times are
a.e. measurable, and the density is a measurable function of their sum on its active event. -/
theorem aemeasurable_bridgeLevelDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hW : ∀ i ω, Continuous fun t => W i t ω) (y : ℝ) :
    AEMeasurable (bridgeLevelDensity W y) P := by
  let σ₁ : Ω → ℝ≥0 := fun ω =>
    LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W 1 · ω) y
  let σ₂ : Ω → ℝ≥0 := fun ω =>
    LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W 2 · ω) y
  let r : Ω → ℝ := fun ω => ((σ₁ ω + σ₂ ω : ℝ≥0) : ℝ)
  have hσ₁ : AEMeasurable σ₁ P := by
    simpa [σ₁] using aemeasurable_hitBelow_brownian (hB 1) (hW 1) y
  have hσ₂ : AEMeasurable σ₂ P := by
    simpa [σ₂] using aemeasurable_hitBelow_brownian (hB 2) (hW 2) y
  have hr : AEMeasurable r P := by
    dsimp [r]
    exact (NNReal.continuous_coe.measurable.comp_aemeasurable (hσ₁.add hσ₂))
  have hactive : NullMeasurableSet {ω | r ω < 1} P :=
    hr.nullMeasurableSet_preimage measurableSet_Iio
  have hbase : Measurable (fun x : ℝ =>
      ENNReal.ofReal ((1 - x) ^ (-(1 / 2 : ℝ)))) := by
    fun_prop
  have hbase' : AEMeasurable (fun ω =>
      ENNReal.ofReal ((1 - r ω) ^ (-(1 / 2 : ℝ)))) P :=
    hbase.comp_aemeasurable hr
  have hweight : AEMeasurable (({ω | r ω < 1}).indicator
      (fun ω => ENNReal.ofReal ((1 - r ω) ^ (-(1 / 2 : ℝ))))) P :=
    hbase'.indicator₀ hactive
  have hEq : ({ω | r ω < 1}.indicator
      (fun ω => ENNReal.ofReal ((1 - r ω) ^ (-(1 / 2 : ℝ)))) : Ω → ℝ≥0∞) =
      fun ω => if r ω < 1 then
        ENNReal.ofReal ((1 - r ω) ^ (-(1 / 2 : ℝ))) else 0 := by
    funext ω
    by_cases hr : r ω < 1 <;> simp [Set.indicator, hr]
  change AEMeasurable (fun ω => if r ω < 1 then
    ENNReal.ofReal ((1 - r ω) ^ (-(1 / 2 : ℝ))) else 0) P
  rw [← hEq]
  exact hweight

/-- The tuple of bridge pieces is a.e. measurable because the bridge path is an a.e.-measurable
continuous-map-valued random variable and each piece map is measurable on path space. -/
theorem aemeasurable_bridgeLevelPieces
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P) (y : ℝ) :
    AEMeasurable (bridgeLevelPieces W hW y) P := by
  have hpieces : Measurable fun f : C(I, ℝ) =>
      (LISPowerLaw.Proofs.BridgeDecomp.fwdPiece f y,
        LISPowerLaw.Proofs.BridgeDecomp.bwdPiece f y,
        LISPowerLaw.Proofs.BridgeDecomp.midPiece f y) :=
    (LISPowerLaw.Proofs.BridgeDecomp.measurable_fwdPiece y).prodMk
      ((LISPowerLaw.Proofs.BridgeDecomp.measurable_bwdPiece y).prodMk
        (LISPowerLaw.Proofs.BridgeDecomp.measurable_midPiece y))
  have hbridge := LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath
    (hB 0) (hW 0)
  change AEMeasurable (fun ω =>
    (LISPowerLaw.Proofs.BridgeDecomp.fwdPiece
        (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y,
      LISPowerLaw.Proofs.BridgeDecomp.bwdPiece
        (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y,
      LISPowerLaw.Proofs.BridgeDecomp.midPiece
        (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y)) P
  exact hpieces.comp_aemeasurable hbridge

/-- The two-sided bridge identity at a fixed positive level is an equality between the law of
the three bridge pieces under the active restriction and a density-weighted law of the stopped
independent Brownian pieces. -/
theorem bridge_twoSided_level_map_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P)
    (y : ℝ) (hy : 0 < y)
    :
    (P.restrict (bridgeLevelEvent W hW y)).map (bridgeLevelPieces W hW y) =
      (P.withDensity (bridgeLevelDensity W y)).map (bridgeLevelStoppedPieces W hW y) := by
  classical
  have hbridge := LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath
    (hB 0) (hW 0)
  have hlevel : MeasurableSet {f : C(I, ℝ) |
      LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y <
        LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y} :=
    measurableSet_lt (LISPowerLaw.Proofs.BridgeDecomp.measurable_fwdHit y)
      (LISPowerLaw.Proofs.BridgeDecomp.measurable_bwdHit y)
  have hE : NullMeasurableSet (bridgeLevelEvent W hW y) P := by
    change NullMeasurableSet
      ((fun ω => LISPowerLaw.bridgePath (W 0) (hW 0) ω) ⁻¹'
        {f : C(I, ℝ) |
          LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y <
            LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y}) P
    exact hbridge.nullMeasurableSet_preimage hlevel
  have hL : AEMeasurable (bridgeLevelPieces W hW y)
      (P.restrict (bridgeLevelEvent W hW y)) :=
    (aemeasurable_bridgeLevelPieces W hW hB y).restrict
  have hw : AEMeasurable (bridgeLevelDensity W y) P :=
    aemeasurable_bridgeLevelDensity W hB hW y
  have hpath₁ : AEMeasurable
      (fun ω => (⟨fun t => W 1 t ω, hW 1 ω⟩ : C(ℝ≥0, ℝ))) P := by
    apply aemeasurable_continuous_path_locallyCompact
    intro t
    exact (hB 1).toIsPreBrownianReal.aemeasurable t
  have hpath₂ : AEMeasurable
      (fun ω => (⟨fun t => W 2 t ω, hW 2 ω⟩ : C(ℝ≥0, ℝ))) P := by
    apply aemeasurable_continuous_path_locallyCompact
    intro t
    exact (hB 2).toIsPreBrownianReal.aemeasurable t
  have hstop₁ : AEMeasurable
      (fun ω => LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 1 · ω) y) P := by
    have hm := (LISPowerLaw.Proofs.BridgeDecomp.measurable_stopBelow y).comp_aemeasurable hpath₁
    change AEMeasurable (fun ω =>
      LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 1 · ω) y) P
    exact hm
  have hstop₂ : AEMeasurable
      (fun ω => LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 2 · ω) y) P := by
    have hm := (LISPowerLaw.Proofs.BridgeDecomp.measurable_stopBelow y).comp_aemeasurable hpath₂
    change AEMeasurable (fun ω =>
      LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 2 · ω) y) P
    exact hm
  have hbridgeRaw : AEMeasurable
      (fun ω => (LISPowerLaw.bridgePath (W 0) (hW 0) ω : I → ℝ)) P := by
    have hraw : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
      apply Measurable.of_eval
      intro t
      exact continuous_eval.measurable.comp (measurable_id.prodMk measurable_const)
    exact hraw.comp_aemeasurable
      (LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath (hB 0) (hW 0))
  have hR0 : AEMeasurable (bridgeLevelStoppedPieces W hW y) P := by
    change AEMeasurable (fun ω =>
      (LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 1 · ω) y,
        LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 2 · ω) y,
        (LISPowerLaw.bridgePath (W 0) (hW 0) ω : I → ℝ))) P
    exact hstop₁.prodMk (hstop₂.prodMk hbridgeRaw)
  have hR : AEMeasurable (bridgeLevelStoppedPieces W hW y)
      (P.withDensity (bridgeLevelDensity W y)) :=
    hR0.mono_ac
      (MeasureTheory.withDensity_absolutelyContinuous P (bridgeLevelDensity W y))
  apply map_restrict_eq_map_withDensity_of_lintegral
    P (bridgeLevelEvent W hW y) (bridgeLevelPieces W hW y)
    (bridgeLevelStoppedPieces W hW y) (bridgeLevelDensity W y) hL hw hR
  intro G hG
  have hX3 := LISPowerLaw.Proofs.BridgeDecomp.lintegral_bridge_twoSided
    W hW hB hind y hy G hG
  have hleft :
      ∫⁻ ω, G (bridgeLevelPieces W hW y ω)
          ∂(P.restrict (bridgeLevelEvent W hW y)) =
        ∫⁻ ω, if ω ∈ bridgeLevelEvent W hW y then
          G (bridgeLevelPieces W hW y ω) else 0 ∂P := by
    rw [← lintegral_indicator₀ hE]
    apply lintegral_congr
    intro ω
    simp [Set.indicator]
  rw [hleft]
  calc
    ∫⁻ ω, if ω ∈ bridgeLevelEvent W hW y then
        G (bridgeLevelPieces W hW y ω) else 0 ∂P =
      ∫⁻ ω, if
        LISPowerLaw.Proofs.BridgeDecomp.fwdHit
          (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y <
        LISPowerLaw.Proofs.BridgeDecomp.bwdHit
          (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y then
        G (LISPowerLaw.Proofs.BridgeDecomp.fwdPiece
          (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y,
          LISPowerLaw.Proofs.BridgeDecomp.bwdPiece
            (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y,
          LISPowerLaw.Proofs.BridgeDecomp.midPiece
            (LISPowerLaw.bridgePath (W 0) (hW 0) ω) y) else 0 ∂P := by
        apply lintegral_congr
        intro ω
        rfl
    _ = ∫⁻ ω, if
        ((LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W 1 t ω) y +
          LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ) < 1 then
        ENNReal.ofReal ((1 -
          ((LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W 1 t ω) y +
            LISPowerLaw.Proofs.BridgeDecomp.hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ)) ^
            (-(1 / 2 : ℝ))) * G (LISPowerLaw.Proofs.BridgeDecomp.stopBelow
              (fun t => W 1 t ω) y,
            LISPowerLaw.Proofs.BridgeDecomp.stopBelow (fun t => W 2 t ω) y,
            (LISPowerLaw.bridgePath (W 0) (hW 0) ω : I → ℝ)) else 0 ∂P := hX3
    _ = ∫⁻ ω, bridgeLevelDensity W y ω * G (bridgeLevelStoppedPieces W hW y ω) ∂P := by
      apply lintegral_congr
      intro ω
      simp [bridgeLevelDensity, bridgeLevelStoppedPieces]

end LISPowerLaw.Proofs.TagBranching

end
