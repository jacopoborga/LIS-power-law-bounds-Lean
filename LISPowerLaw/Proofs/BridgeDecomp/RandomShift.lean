module

public import LISPowerLaw.Proofs.BridgeDecomp.CyclicShift
public import LISPowerLaw.Proofs.Brownian.FirstArgminMeasurable

/-! Measurable continuous-path versions for bridge shifts with random tags. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

open LISPowerLaw

/-- A measurable family of transformations with a common pushforward law preserves independence
from an independent tag. -/
theorem map_fiberwise_constLaw_prod {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) (F : α × β → γ) (hF : Measurable F)
    (ν : Measure γ)
    (hFiber : ∀ y, (P.map X).map (fun x => F (x, y)) = ν) :
    P.map (fun ω => (F (X ω, Y ω), Y ω)) = ν.prod (P.map Y) := by
  let μ : Measure α := P.map X
  let νY : Measure β := P.map Y
  let H : α × β → γ × β := fun z => (F z, z.2)
  have hH : Measurable H := hF.prodMk measurable_snd
  have hPair : P.map (fun ω => (X ω, Y ω)) = μ.prod νY := by
    exact hind.map_prod_eq_prod_map_map hX hY
  calc
    P.map (fun ω => (F (X ω, Y ω), Y ω)) =
        (P.map (fun ω => (X ω, Y ω))).map H := by
      rw [AEMeasurable.map_map_of_aemeasurable hH.aemeasurable (hX.prodMk hY)]
      rfl
    _ = (μ.prod νY).map H := by rw [hPair]
    _ = ν.prod νY := by
      classical
      apply Measure.ext_prod
      intro s t hs ht
      rw [Measure.map_apply hH (hs.prod ht), Measure.prod_apply_symm
        (hH (hs.prod ht))]
      have hsection (y : β) :
          μ ((fun x => (F (x, y), y)) ⁻¹' (s ×ˢ t)) =
            if y ∈ t then ν s else 0 := by
        by_cases hy : y ∈ t
        · have hpre : (fun x => (F (x, y), y)) ⁻¹' (s ×ˢ t) =
              (fun x => F (x, y)) ⁻¹' s := by
            ext x
            simp [hy]
          have hμmap : μ ((fun x => F (x, y)) ⁻¹' s) = ν s := by
            have hlaw : μ.map (fun x => F (x, y)) = ν := by
              simpa [μ] using hFiber y
            have h := congrArg (fun q : Measure γ => q s) hlaw
            have hmap : (μ.map (fun x => F (x, y))) s =
                μ ((fun x => F (x, y)) ⁻¹' s) :=
              Measure.map_apply (hF.comp (measurable_id.prodMk measurable_const)) hs
            exact hmap.symm.trans h
          rw [hpre, hμmap]
          simp [hy]
        · have hpre : (fun x => (F (x, y), y)) ⁻¹' (s ×ˢ t) = ∅ := by
            ext x
            simp [hy]
          rw [hpre]
          simp [hy]
      change (∫⁻ y, μ ((fun x => (F (x, y), y)) ⁻¹' (s ×ˢ t)) ∂νY) =
        (ν.prod νY) (s ×ˢ t)
      rw [lintegral_congr_ae (Filter.Eventually.of_forall hsection)]
      have hfun : (fun y => if y ∈ t then ν s else 0) =
          t.indicator (fun _ => ν s) := by
        funext y
        by_cases hy : y ∈ t <;> simp [hy]
      rw [hfun, lintegral_indicator_const ht]
      rw [Measure.prod_prod]


private theorem measurable_bridgePath_comap_process {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => W t ω) :
    Measurable[MeasurableSpace.comap (fun ω t => W t ω) inferInstance]
      (fun ω => bridgePath W hcont ω) := by
  let mW : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => W t ω) inferInstance
  let Z : Ω → I → ℝ := fun ω t => W (t : ℝ).toNNReal ω - (t : ℝ) * W 1 ω
  have hW : Measurable[mW] (fun ω t => W t ω) := comap_measurable _
  have hZ : Measurable[mW] Z := by
    apply measurable_pi_iff.mpr
    intro t
    exact ((measurable_pi_apply ((t : ℝ).toNNReal)).comp hW).sub
      (measurable_const.mul ((measurable_pi_apply 1).comp hW))
  let T : Set (I → ℝ) := {g | Continuous g}
  have hZT : Measurable[mW] (fun ω => (⟨Z ω, (bridgePath W hcont ω).continuous⟩ :
      {g : I → ℝ // g ∈ T})) := by
    exact hZ.subtype_mk (h := fun ω => (bridgePath W hcont ω).continuous)
  let e : C(I, ℝ) ≃ᵐ {g : I → ℝ // g ∈ T} :=
    MeasurableEquiv.continuousMapToFun I ℝ
  have heq : (fun ω => e.symm (⟨Z ω, (bridgePath W hcont ω).continuous⟩ :
      {g : I → ℝ // g ∈ T})) = (fun ω => bridgePath W hcont ω) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← heq]
  exact e.symm.measurable.comp hZT

/-- The bridge path is independent of every random tag independent of the Brownian process. -/
theorem indepFun_bridgePath_tag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => W t ω)
    (V : Ω → I) (hWV : IndepFun (fun ω t => W t ω) V P) :
    IndepFun (fun ω => bridgePath W hcont ω) V P := by
  let mW : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => W t ω) inferInstance
  have hbridge : Measurable[mW] (fun ω => bridgePath W hcont ω) :=
    measurable_bridgePath_comap_process hcont
  have hleft : MeasurableSpace.comap (fun ω => bridgePath W hcont ω) inferInstance ≤ mW :=
    hbridge.comap_le
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (IndepFun_iff_Indep _ _ P |>.1 hWV) hleft
/-- Lebesgue measure on the unit interval is invariant under cyclic rotation. -/
theorem map_rotateUnitInterval_volume (τ : I) :
    Measure.map (fun t : I => LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t)
      (volume : Measure I) = volume := by
  classical
  let rot : I → I := fun t =>
    LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t
  have hrot : Measurable rot := by
    dsimp [rot, LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
    exact continuous_projIcc.measurable.comp (measurable_fract.comp
      ((measurable_subtypeVal.const_add (τ : ℝ))))
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hrot hB]
  let B' : Set ℝ := (Subtype.val : I → ℝ) '' B
  have hB'meas : MeasurableSet B' :=
    unitInterval.measurableEmbedding_subtypeVal.measurableSet_image' hB
  have hB' : volume B' = volume B := by
    rw [unitInterval.volume_apply]
  have hBsub : B' ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨t, ht, rfl⟩
    exact t.property
  let S : Set I := rot ⁻¹' B
  let t₀ : I := ⟨1 - (τ : ℝ), by constructor <;> linarith [τ.property.1, τ.property.2]⟩
  let S₁ : Set I := {t | (τ : ℝ) + (t : ℝ) ∈ B'}
  let S₂ : Set I := {t | (τ : ℝ) - 1 + (t : ℝ) ∈ B'}
  have hS_ae : S =ᵐ[volume] S₁ ∪ S₂ := by
    have hnot : ∀ᵐ t : I ∂(volume : Measure I),
      t ≠ 1 ∧ t ≠ t₀ := by
      filter_upwards [Measure.ae_ne (volume : Measure I) (1 : I),
        Measure.ae_ne (volume : Measure I) t₀] with t h1 h0
      exact ⟨h1, h0⟩
    filter_upwards [hnot] with t ht
    dsimp [S, S₁, S₂, rot]
    have hq0 : 0 ≤ (τ : ℝ) + (t : ℝ) := add_nonneg τ.property.1 t.property.1
    have hq2 : (τ : ℝ) + (t : ℝ) < 2 := by
      have ht1 : (t : ℝ) < 1 := by
        have hne : t ≠ 1 := ht.1
        have hlt : (t : ℝ) ≤ 1 := t.property.2
        by_contra h
        have heq : (t : ℝ) = 1 := le_antisymm hlt (le_of_not_gt h)
        exact hne (Subtype.ext heq)
      nlinarith [τ.property.2, ht1]
    have hrotval :
        ((LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t : I) : ℝ) =
          Int.fract ((τ : ℝ) + (t : ℝ)) := by
      exact congrArg Subtype.val (Set.projIcc_of_mem _
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    constructor
    · intro hs
      have hmemrot : (rot t : ℝ) ∈ B' := ⟨rot t, hs, rfl⟩
      have hmem : Int.fract ((τ : ℝ) + (t : ℝ)) ∈ B' := by
        rw [← hrotval]
        exact hmemrot
      by_cases hlt : (τ : ℝ) + (t : ℝ) < 1
      · exact Or.inl (by
          change (τ : ℝ) + (t : ℝ) ∈ B'
          rwa [Int.fract_eq_self.mpr ⟨hq0, hlt⟩] at hmem)
      · have hsumlt : (τ : ℝ) + (t : ℝ) < 2 := hq2
        have hsub0 : 0 ≤ (τ : ℝ) + (t : ℝ) - 1 := by linarith
        have hsub1 : (τ : ℝ) + (t : ℝ) - 1 < 1 := by linarith
        have hfract : Int.fract ((τ : ℝ) + (t : ℝ)) =
            (τ : ℝ) - 1 + (t : ℝ) := by
          rw [← Int.fract_sub_one]
          rw [Int.fract_eq_self.mpr ⟨hsub0, hsub1⟩]
          ring
        exact Or.inr (by change (τ : ℝ) - 1 + (t : ℝ) ∈ B'; rw [← hfract]; exact hmem)
    · intro hs
      rcases hs with h1 | h2
      · have hq1 : (τ : ℝ) + (t : ℝ) < 1 := by
          have htB : (τ : ℝ) + (t : ℝ) ∈ B' := h1
          have hle := (hBsub htB).2
          by_contra hnotlt
          have heq : (τ : ℝ) + (t : ℝ) = 1 := le_antisymm hle (le_of_not_gt hnotlt)
          have ht0 : t = t₀ := by
            apply Subtype.ext
            dsimp [t₀]
            linarith
          exact ht.2 ht0
        have hfract : Int.fract ((τ : ℝ) + (t : ℝ)) = (τ : ℝ) + (t : ℝ) :=
          Int.fract_eq_self.mpr ⟨hq0, hq1⟩
        have hval : (rot t : ℝ) = (τ : ℝ) + (t : ℝ) := by
          dsimp [rot, LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
          exact congrArg Subtype.val (Set.projIcc_of_mem _
            ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) |>.trans hfract
        obtain ⟨t', ht', hval'⟩ := h1
        have hteq : rot t = t' := Subtype.ext (hval.trans hval'.symm)
        change rot t ∈ B
        rw [hteq]
        exact ht'
      · have hqlo : 1 ≤ (τ : ℝ) + (t : ℝ) := by
          have hmem : (τ : ℝ) - 1 + (t : ℝ) ∈ B' := h2
          have hlo := (hBsub hmem).1
          linarith
        have hsub0 : 0 ≤ (τ : ℝ) + (t : ℝ) - 1 := by linarith
        have hsub1 : (τ : ℝ) + (t : ℝ) - 1 < 1 := by
          have ht1 : (t : ℝ) < 1 := by
            have hne : t ≠ 1 := ht.1
            have hlt : (t : ℝ) ≤ 1 := t.property.2
            by_contra h
            have heq : (t : ℝ) = 1 := le_antisymm hlt (le_of_not_gt h)
            exact hne (Subtype.ext heq)
          nlinarith [τ.property.2, ht1]
        have hfract : Int.fract ((τ : ℝ) + (t : ℝ)) =
            (τ : ℝ) - 1 + (t : ℝ) := by
          rw [← Int.fract_sub_one]
          rw [Int.fract_eq_self.mpr ⟨hsub0, hsub1⟩]
          ring
        have hval : (rot t : ℝ) = (τ : ℝ) - 1 + (t : ℝ) := by
          dsimp [rot, LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
          exact congrArg Subtype.val (Set.projIcc_of_mem _
            ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) |>.trans hfract
        obtain ⟨t', ht', hval'⟩ := h2
        have hteq : rot t = t' := Subtype.ext (hval.trans hval'.symm)
        change rot t ∈ B
        rw [hteq]
        exact ht'
  have hS1_image : (Subtype.val : I → ℝ) '' S₁ =
      (fun x : ℝ => (τ : ℝ) + x) ⁻¹' (B' ∩ Set.Icc (τ : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor
      · exact ht
      · have hmem : (τ : ℝ) + (t : ℝ) ∈ B' := ht
        have hle := (hBsub hmem).2
        constructor <;> linarith [τ.property.1, t.property.1]
    · intro hx
      refine ⟨⟨x, ?_⟩, hx.1, rfl⟩
      have hxτ := hx.2
      constructor <;> linarith [hxτ.1, hxτ.2, τ.property.1, τ.property.2]
  have hS2_image : (Subtype.val : I → ℝ) '' S₂ =
      (fun x : ℝ => (τ : ℝ) - 1 + x) ⁻¹' (B' ∩ Set.Icc 0 (τ : ℝ)) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor
      · exact ht
      · have hmem : (τ : ℝ) - 1 + (t : ℝ) ∈ B' := ht
        have hlo := (hBsub hmem).1
        have hle : (τ : ℝ) - 1 + (t : ℝ) ≤ (τ : ℝ) := by linarith [t.property.2]
        exact ⟨by linarith [hlo], hle⟩
    · intro hx
      refine ⟨⟨x, ?_⟩, hx.1, rfl⟩
      constructor <;> linarith [hx.2.1, hx.2.2, τ.property.1, τ.property.2]
  have htrans (c : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
      volume ((fun x : ℝ => c + x) ⁻¹' A) = volume A := by
    have hp : MeasurePreserving (fun x : ℝ => c + x) volume volume :=
      measurePreserving_add_left volume c
    calc
      volume ((fun x : ℝ => c + x) ⁻¹' A) = Measure.map (fun x : ℝ => c + x) volume A := by
        symm
        exact Measure.map_apply (by fun_prop) hA
      _ = volume A := by rw [hp.map_eq]
  have hS1 : volume S₁ = volume (B' ∩ Set.Icc (τ : ℝ) 1) := by
    rw [unitInterval.volume_apply, hS1_image]
    exact htrans (τ : ℝ) _ (hB'meas.inter measurableSet_Icc)
  have hS2 : volume S₂ = volume (B' ∩ Set.Icc 0 (τ : ℝ)) := by
    rw [unitInterval.volume_apply, hS2_image]
    exact htrans ((τ : ℝ) - 1) _ (hB'meas.inter measurableSet_Icc)
  have hS1S2 : volume (S₁ ∩ S₂) = 0 := by
    apply le_antisymm
    · have hsubset : S₁ ∩ S₂ ⊆ {t : I | (t : ℝ) = 1 - (τ : ℝ)} := by
        intro t ht
        have h1 := ht.1
        have h2 := ht.2
        have hB1 := hBsub h1
        have hB2 := hBsub h2
        have hq : (τ : ℝ) + (t : ℝ) = 1 :=
          le_antisymm hB1.2 (by linarith [hB2.1])
        change (t : ℝ) = 1 - (τ : ℝ)
        linarith
      calc
        volume (S₁ ∩ S₂) ≤ volume {t : I | (t : ℝ) = 1 - (τ : ℝ)} := measure_mono hsubset
        _ = 0 := by
          have hset : {t : I | (t : ℝ) = 1 - (τ : ℝ)} = {t₀} := by
            ext t
            simp [t₀, Subtype.ext_iff]
          rw [hset]
          simp
    · exact bot_le
  have hS₂meas : MeasurableSet S₂ := by
    exact hB'meas.preimage (measurable_subtypeVal.const_add ((τ : ℝ) - 1))
  have hunion : volume (S₁ ∪ S₂) = volume S₁ + volume S₂ := by
    have h := measure_union_add_inter (μ := (volume : Measure I)) S₁ hS₂meas
    rw [hS1S2, add_zero] at h
    exact h
  have hpartition :
      volume (B' ∩ Set.Icc (τ : ℝ) 1) + volume (B' ∩ Set.Icc 0 (τ : ℝ)) = volume B' := by
    have hleft : (B' ∩ Set.Icc (τ : ℝ) 1) ∪ (B' ∩ Set.Icc 0 (τ : ℝ)) = B' := by
      ext x
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hx01 := hBsub hx
        by_cases hτx : (τ : ℝ) ≤ x
        · exact Or.inl ⟨hx, hτx, hx01.2⟩
        · exact Or.inr ⟨hx, hx01.1, le_of_not_ge hτx⟩
    have hinter : volume ((B' ∩ Set.Icc (τ : ℝ) 1) ∩
        (B' ∩ Set.Icc 0 (τ : ℝ))) = 0 := by
      apply le_antisymm
      · have hsub : (B' ∩ Set.Icc (τ : ℝ) 1) ∩
            (B' ∩ Set.Icc 0 (τ : ℝ)) ⊆ {x : ℝ | x = τ} := by
          intro x hx
          change x = τ
          exact le_antisymm hx.2.2.2 hx.1.2.1
        calc
          volume ((B' ∩ Set.Icc (τ : ℝ) 1) ∩
              (B' ∩ Set.Icc 0 (τ : ℝ))) ≤ volume {x : ℝ | x = τ} := measure_mono hsub
          _ = 0 := by simp
      · exact bot_le
    have hCmeas : MeasurableSet (B' ∩ Set.Icc 0 (τ : ℝ)) :=
      hB'meas.inter measurableSet_Icc
    have hu := measure_union_add_inter (μ := (volume : Measure ℝ))
      (B' ∩ Set.Icc (τ : ℝ) 1) hCmeas
    rw [hleft, hinter, add_zero] at hu
    exact hu.symm
  have hSmeasure : volume S = volume B := by
    calc
      volume S = volume (S₁ ∪ S₂) := measure_congr hS_ae
      _ = volume S₁ + volume S₂ := hunion
      _ = volume B' := by rw [hS1, hS2, hpartition]
      _ = volume B := hB'
  exact hSmeasure

/-- Rotating an independent uniform tag by a measurable shift selected from the path leaves the
tag uniform and independent of that path. -/
theorem map_pathDependent_rotate_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → C(I, ℝ)} {U : Ω → I}
    (hX : AEMeasurable X P) (hU : HasLaw U (volume : Measure I) P)
    (hind : IndepFun U X P) (τ : C(I, ℝ) → I) (hτ : Measurable τ) :
    P.map (fun ω =>
      (LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ (X ω)) (U ω), X ω)) =
      (volume : Measure I).prod (P.map X) := by
  let F : I × C(I, ℝ) → I := fun z =>
    LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ z.2) z.1
  have hF : Measurable F := by
    change Measurable (fun z : I × C(I, ℝ) =>
      Set.projIcc 0 1 zero_le_one
        (Int.fract ((τ z.2 : ℝ) + (z.1 : ℝ))))
    exact continuous_projIcc.measurable.comp (measurable_fract.comp
      ((measurable_subtypeVal.comp (hτ.comp measurable_snd)).add
        (measurable_subtypeVal.comp measurable_fst)))
  have hFiber (x : C(I, ℝ)) :
      (P.map U).map (fun u => F (u, x)) = volume := by
    calc
      (P.map U).map (fun u => F (u, x)) =
          (volume : Measure I).map
            (fun u => LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ x) u) := by
        rw [hU.map_eq]
      _ = volume := map_rotateUnitInterval_volume (τ x)
  have hjoint := map_fiberwise_constLaw_prod hU.aemeasurable hX hind F hF
    (volume : Measure I) hFiber
  simpa [F] using hjoint

/-- The raw Vervaat transform is measurable as a function of the continuous path. -/
theorem measurable_vervaat_raw : Measurable (fun f : C(I, ℝ) => (vervaat f : I → ℝ)) := by
  have hτ : Measurable (firstArgmin : C(I, ℝ) → I) :=
    LISPowerLaw.Brownian.measurable_firstArgmin
  apply measurable_pi_iff.mpr
  intro t
  have harg : Measurable (fun f : C(I, ℝ) =>
      Set.projIcc 0 1 zero_le_one
        (Int.fract ((firstArgmin f : ℝ) + (t : ℝ)))) := by
    exact continuous_projIcc.measurable.comp (measurable_fract.comp
      ((measurable_subtypeVal.comp hτ).add_const (t : ℝ)))
  have heval : Measurable (fun f : C(I, ℝ) =>
      f (Set.projIcc 0 1 zero_le_one (Int.fract ((firstArgmin f : ℝ) + (t : ℝ))))) :=
    continuous_eval.measurable.comp (measurable_id.prodMk harg)
  have hmin : Measurable (fun f : C(I, ℝ) => f (firstArgmin f)) :=
    continuous_eval.measurable.comp (measurable_id.prodMk hτ)
  exact heval.sub hmin

/-- A path-dependent rotation of an independent uniform tag stays independent of every
measurable function of the path. -/
theorem map_pathDependent_rotate_uniform_image {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → C(I, ℝ)} {U : Ω → I} (hX : AEMeasurable X P)
    (hU : HasLaw U (volume : Measure I) P) (hind : IndepFun U X P)
    (τ : C(I, ℝ) → I) (hτ : Measurable τ) (G : C(I, ℝ) → γ) (hG : Measurable G) :
    P.map (fun ω =>
      (LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ (X ω)) (U ω), G (X ω))) =
      (volume : Measure I).prod (P.map fun ω => G (X ω)) := by
  let R : I × C(I, ℝ) → I := fun z =>
    LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ z.2) z.1
  have hR : Measurable R := by
    change Measurable (fun z : I × C(I, ℝ) =>
      Set.projIcc 0 1 zero_le_one (Int.fract ((τ z.2 : ℝ) + (z.1 : ℝ))))
    exact continuous_projIcc.measurable.comp (measurable_fract.comp
      ((measurable_subtypeVal.comp (hτ.comp measurable_snd)).add
        (measurable_subtypeVal.comp measurable_fst)))
  let H : I × C(I, ℝ) → I × γ := fun z => (z.1, G z.2)
  have hH : Measurable H := measurable_fst.prodMk (hG.comp measurable_snd)
  have hpair : AEMeasurable (fun ω =>
      (LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ (X ω)) (U ω), X ω)) P :=
    (hR.prodMk measurable_snd).aemeasurable.comp_aemeasurable
      (hU.aemeasurable.prodMk hX)
  have hrot := map_pathDependent_rotate_uniform hX hU hind τ hτ
  calc
    P.map (fun ω =>
        (LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ (X ω)) (U ω), G (X ω))) =
        (P.map (fun ω =>
          (LISPowerLaw.Proofs.Regularity.rotateUnitInterval (τ (X ω)) (U ω), X ω))).map H := by
            rw [AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hpair]
            rfl
    _ = ((volume : Measure I).prod (P.map X)).map H := by rw [hrot]
    _ = ((volume : Measure I).map id).prod ((P.map X).map G) := by
          change Measure.map (Prod.map id G) ((volume : Measure I).prod (P.map X)) = _
          exact (Measure.map_prod_map (volume : Measure I) (P.map X)
            measurable_id hG).symm
    _ = (volume : Measure I).prod (P.map fun ω => G (X ω)) := by
          rw [Measure.map_id]
          congr 1
          exact AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hX
/-- A random cyclic shift of a Brownian bridge has a measurable continuous-path version. -/
theorem exists_measurable_randomCyclicShift_bridgePath_version
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (V : Ω → I)
    (hV : HasLaw V (volume : Measure I) P) :
    ∃ X : Ω → C(I, ℝ), Measurable X ∧ ∀ᵐ ω ∂P, ∀ t : I,
      X ω t = cyclicShift (bridgePath W hcont ω) (V ω) t := by
  let Z : Ω → I → ℝ := fun ω t =>
    cyclicShift (bridgePath W hcont ω) (V ω) t
  have hpath : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have htime : AEMeasurable (fun ω => V ω) P := hV.aemeasurable
  have hcoord (t : I) : AEMeasurable (fun ω => Z ω t) P := by
    let T : Ω → I := fun ω =>
      Set.projIcc 0 1 zero_le_one (Int.fract ((V ω : ℝ) + (t : ℝ)))
    have hT : AEMeasurable T P := by
      dsimp [T]
      exact continuous_projIcc.measurable.aemeasurable.comp_aemeasurable
        (measurable_fract.aemeasurable.comp_aemeasurable
          ((continuous_subtypeVal.measurable.aemeasurable.comp_aemeasurable htime).add_const
            (t : ℝ)))
    have hEval : AEMeasurable (fun ω => bridgePath W hcont ω (T ω)) P := by
      exact continuous_eval.measurable.aemeasurable.comp_aemeasurable (hpath.prodMk hT)
    have hBase : AEMeasurable (fun ω => bridgePath W hcont ω (V ω)) P := by
      exact continuous_eval.measurable.aemeasurable.comp_aemeasurable (hpath.prodMk htime)
    change AEMeasurable
      (fun ω => bridgePath W hcont ω (T ω) - bridgePath W hcont ω (V ω)) P
    exact hEval.sub hBase
  have hZnull : NullMeasurable Z P := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply nullMeasurable_generateFrom
    rintro s ⟨t, A, hA, rfl⟩
    exact (hcoord t).nullMeasurable hA
  have hZcont : ∀ᵐ ω ∂P, Continuous (Z ω) := by
    filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
      with ω hend
    have hEq : Z ω = fun t : I =>
        bridgePath W hcont ω
          (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (V ω) t) -
            bridgePath W hcont ω (V ω) := by
      funext t
      exact cyclicShift_eq_cyclicPoint_eval hend (V ω) t
    rw [hEq]
    exact LISPowerLaw.Proofs.BridgeLaw.continuous_cyclicShiftPath
      (bridgePath W hcont ω) hend (V ω)
  have hZ : AEMeasurable Z P := hZnull.aemeasurable_of_aerange
    (t := {g : I → ℝ | Continuous g}) (by
      filter_upwards [hZcont] with ω hω
      exact hω)
  obtain ⟨X, hX, hXeq⟩ :=
    LISPowerLaw.Proofs.Regularity.exists_measurable_continuous_path_version hZ hZcont
  refine ⟨X, hX, ?_⟩
  filter_upwards [hXeq] with ω hω t
  exact congrFun hω t

/-- A uniform independent cyclic shift preserves the Brownian bridge path law jointly with its
tag. -/
theorem map_cyclicShift_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (V : Ω → I) (hV : HasLaw V (volume : Measure I) P)
    (hWV : IndepFun (fun ω t => W t ω) V P) :
    P.map (fun ω => (cyclicShift (bridgePath W hcont ω) (V ω), V ω)) =
      (P.map (fun ω => ⇑(bridgePath W hcont ω))).prod (volume : Measure I) := by
  let X : Ω → C(I, ℝ) := fun ω => bridgePath W hcont ω
  let Φ : C(I, ℝ) × I → (I → ℝ) := fun z t => cyclicShift z.1 z.2 t
  have hΦ : Measurable Φ := by
    apply measurable_pi_iff.mpr
    intro t
    let arg : C(I, ℝ) × I → I := fun z =>
      Set.projIcc 0 1 zero_le_one (Int.fract ((z.2 : ℝ) + (t : ℝ)))
    have harg : Measurable arg := by
      exact continuous_projIcc.measurable.comp (measurable_fract.comp
        ((measurable_subtypeVal.comp measurable_snd).add_const (t : ℝ)))
    have heval : Measurable (fun z : C(I, ℝ) × I => z.1 (arg z)) :=
      continuous_eval.measurable.comp (measurable_fst.prodMk harg)
    have hbase : Measurable (fun z : C(I, ℝ) × I => z.1 z.2) :=
      continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd)
    exact heval.sub hbase
  have hX : AEMeasurable X P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hind : IndepFun X V P := indepFun_bridgePath_tag hcont V hWV
  let ν : Measure (I → ℝ) := P.map (fun ω => ⇑(bridgePath W hcont ω))
  have hFiber (v : I) : (P.map X).map (fun f => Φ (f, v)) = ν := by
    obtain ⟨Xv, hXv, hXeq, hXlaw⟩ := map_cyclicShift_bridge_fixed hW hcont v
    have hcoerce : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
      apply Measurable.of_eval
      intro t
      exact (continuous_eval_const t).measurable
    have hshift :
        P.map (fun ω => (Xv ω : I → ℝ)) =
          P.map (fun ω t => cyclicShift (bridgePath W hcont ω) v t) := by
      apply Measure.map_congr
      filter_upwards [hXeq] with ω hω
      funext t
      exact hω t
    have hlawRaw : P.map (fun ω => (Xv ω : I → ℝ)) = ν := by
      calc
        P.map (fun ω => (Xv ω : I → ℝ)) = (P.map Xv).map (fun f : C(I, ℝ) => (f : I → ℝ)) := by
          symm
          exact Measure.map_map hcoerce hXv
        _ = (P.map X).map (fun f : C(I, ℝ) => (f : I → ℝ)) := by rw [hXlaw]
        _ = ν := by
          dsimp [ν, X]
          exact AEMeasurable.map_map_of_aemeasurable hcoerce.aemeasurable hX
    have hsection : Measurable (fun f : C(I, ℝ) => Φ (f, v)) :=
      hΦ.comp (measurable_id.prodMk measurable_const)
    calc
      (P.map X).map (fun f => Φ (f, v)) = P.map (fun ω => Φ (X ω, v)) :=
        AEMeasurable.map_map_of_aemeasurable hsection.aemeasurable hX
      _ = P.map (fun ω t => cyclicShift (bridgePath W hcont ω) v t) := rfl
      _ = P.map (fun ω => (Xv ω : I → ℝ)) := hshift.symm
      _ = ν := hlawRaw
  have hjoint := map_fiberwise_constLaw_prod hX hV.aemeasurable hind Φ hΦ ν hFiber
  calc
    P.map (fun ω => (cyclicShift (bridgePath W hcont ω) (V ω), V ω)) =
        P.map (fun ω => (Φ (X ω, V ω), V ω)) := by
      congr 1
    _ = ν.prod (P.map V) := hjoint
    _ = (P.map (fun ω => ⇑(bridgePath W hcont ω))).prod (volume : Measure I) := by
      dsimp [ν]
      rw [hV.map_eq]


/-- A fixed cyclic shift preserves the bridge law as a raw function-valued path. -/
theorem map_cyclicShift_bridge_raw_fixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (v : I) :
    P.map (fun ω t => cyclicShift (bridgePath W hcont ω) v t) =
      (P.map (fun ω => bridgePath W hcont ω)).map (fun f : C(I, ℝ) => (f : I → ℝ)) := by
  obtain ⟨X, hX, hXeq, hXlaw⟩ := map_cyclicShift_bridge_fixed hW hcont v
  have hcoerce : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
    apply Measurable.of_eval
    intro t
    exact (continuous_eval_const t).measurable
  have hshift : P.map (fun ω t => cyclicShift (bridgePath W hcont ω) v t) =
      P.map (fun ω => (X ω : I → ℝ)) := by
    apply Measure.map_congr
    filter_upwards [hXeq] with ω hω
    funext t
    exact (hω t).symm
  calc
    P.map (fun ω t => cyclicShift (bridgePath W hcont ω) v t) =
        P.map (fun ω => (X ω : I → ℝ)) := hshift
    _ = (P.map X).map (fun f : C(I, ℝ) => (f : I → ℝ)) := by
      symm
      exact Measure.map_map hcoerce hX
    _ = (P.map (fun ω => bridgePath W hcont ω)).map
        (fun f : C(I, ℝ) => (f : I → ℝ)) := by rw [hXlaw]
end LISPowerLaw.Proofs.BridgeDecomp

end
