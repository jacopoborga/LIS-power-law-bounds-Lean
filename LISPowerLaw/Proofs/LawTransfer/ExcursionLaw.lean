module

public import LISPowerLaw.Proofs.LawTransfer.PermutationLaw
public import LISPowerLaw.Proofs.LawTransfer.LISChoice
public import LISPowerLaw.Proofs.Regularity.PathMeasurability
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal ENNReal

namespace LISPowerLaw.Proofs.LawTransfer

open LISPowerLaw

private theorem isCompact_Iic_I (a : I) : IsCompact (Set.Iic a : Set I) := by
  rw [← Set.Icc_bot]
  exact isCompact_Icc

private theorem firstArgmin_le_iff (f : C(I, ℝ)) (a : I) :
    firstArgmin f ≤ a ↔ ∀ u : I, ∃ s : I, s ≤ a ∧ f s ≤ f u := by
  have hS : IsClosed {s : I | ∀ u : I, f s ≤ f u} := by
    rw [show {s : I | ∀ u : I, f s ≤ f u} = ⋂ u : I, {s : I | f s ≤ f u} by ext; simp]
    exact isClosed_iInter fun u => isClosed_le f.continuous continuous_const
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := I))
    f.continuous.continuousOn
  have hne : {s : I | ∀ u : I, f s ≤ f u}.Nonempty := ⟨m, fun u => hm (Set.mem_univ u)⟩
  constructor
  · intro h u
    exact ⟨firstArgmin f, h, hS.csInf_mem hne (OrderBot.bddBelow _) u⟩
  · intro h
    obtain ⟨s, hs, hsm⟩ := (isCompact_Iic_I a).exists_isMinOn
      (Set.nonempty_Iic (a := a)) f.continuous.continuousOn
    have hsmin : ∀ u, f s ≤ f u := fun u => by
      obtain ⟨v, hva, hvu⟩ := h u
      exact (hsm hva).trans hvu
    exact (csInf_le (OrderBot.bddBelow _) hsmin).trans hs

private theorem firstArgmin_isClosed_aux (a u : I) :
    IsClosed {f : C(I, ℝ) | ∃ s : I, s ≤ a ∧ f s ≤ f u} := by
  have hcompact : CompactSpace (Set.Iic a) :=
    isCompact_iff_compactSpace.mp (isCompact_Iic_I a)
  have hc : IsClosed {q : C(I, ℝ) × Set.Iic a | q.1 q.2 ≤ q.1 u} := by
    refine isClosed_le ?_ ?_
    · exact continuous_eval.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    · exact continuous_eval.comp (continuous_fst.prodMk continuous_const)
  have hm := isClosedMap_fst_of_compactSpace (X := C(I, ℝ)) (Y := Set.Iic a) _ hc
  convert hm using 1
  ext f
  simp

private theorem measurable_firstArgmin : Measurable (firstArgmin : C(I, ℝ) → I) := by
  refine measurable_of_Iic fun a => ?_
  have hpre : (firstArgmin : C(I, ℝ) → I) ⁻¹' Set.Iic a =
      ⋂ u : I, {f : C(I, ℝ) | ∃ s : I, s ≤ a ∧ f s ≤ f u} := by
    ext f
    simpa using firstArgmin_le_iff f a
  rw [hpre]
  exact (isClosed_iInter fun u => firstArgmin_isClosed_aux a u).measurableSet

private theorem measurable_vervaat_raw :
    Measurable (fun f : C(I, ℝ) => (vervaat f : I → ℝ)) := by
  apply measurable_pi_iff.mpr
  intro t
  simp only [vervaat]
  let arg : C(I, ℝ) → I := fun f =>
    Set.projIcc 0 1 zero_le_one (Int.fract ((firstArgmin f : ℝ) + (t : ℝ)))
  have harg : Measurable arg := by
    have hreal : Measurable fun f : C(I, ℝ) => (firstArgmin f : ℝ) + (t : ℝ) :=
      (measurable_firstArgmin.subtypeVal).add measurable_const
    change Measurable (fun f => Set.projIcc 0 1 zero_le_one
      (Int.fract ((firstArgmin f : ℝ) + (t : ℝ))))
    exact continuous_projIcc.measurable.comp (measurable_fract.comp hreal)
  have heval : Measurable fun f : C(I, ℝ) => f (arg f) :=
    continuous_eval.measurable.comp (measurable_id.prodMk harg)
  have hminEval : Measurable fun f : C(I, ℝ) => f (firstArgmin f) :=
    continuous_eval.measurable.comp (measurable_id.prodMk measurable_firstArgmin)
  exact heval.sub hminEval

/-- Continuous-path laws are determined by all finite-dimensional distributions. -/
theorem continuousPath_map_eq_of_finDim_map_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : Ω → C(I, ℝ)) (Y : Ω' → C(I, ℝ))
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P')
    (hfd : ∀ J : Finset I,
      P.map (fun ω => J.restrict (fun t => X ω t)) =
        P'.map (fun ω' => J.restrict (fun t => Y ω' t))) :
    P.map X = P'.map Y := by
  let c : C(I, ℝ) → I → ℝ := fun f => f
  let Cyl : Set (Set C(I, ℝ)) :=
    (fun s : Set (I → ℝ) => c ⁻¹' s) '' measurableCylinders (fun _ : I => ℝ)
  have hgen : (inferInstance : MeasurableSpace C(I, ℝ)) = MeasurableSpace.generateFrom Cyl := by
    calc
      (inferInstance : MeasurableSpace C(I, ℝ)) =
          MeasurableSpace.comap c (inferInstance : MeasurableSpace (I → ℝ)) := by
            rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
            simp [MeasurableSpace.pi, c, MeasurableSpace.comap_iSup, Function.comp_def]
      _ = MeasurableSpace.comap c
          (MeasurableSpace.generateFrom (measurableCylinders (fun _ : I => ℝ))) := by
            rw [generateFrom_measurableCylinders]
      _ = MeasurableSpace.generateFrom Cyl := MeasurableSpace.comap_generateFrom
  have hpi : IsPiSystem Cyl := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ _
    refine ⟨s ∩ t, inter_mem_measurableCylinders hs ht, ?_⟩
    ext f
    simp [c]
  let μ : Measure C(I, ℝ) := P.map X
  let ν : Measure C(I, ℝ) := P'.map Y
  have hCyl : ∀ s ∈ Cyl, μ s = ν s := by
    rintro s ⟨t, ht, rfl⟩
    obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    have hc : Measurable c := by
      apply Measurable.of_eval
      intro x
      exact (continuous_eval_const x).measurable
    have hVX : AEMeasurable (fun ω => J.restrict (fun t => X ω t)) P :=
      aemeasurable_pi_iff.mpr fun t =>
        (continuous_eval_const (t : I)).measurable.aemeasurable.comp_aemeasurable hX
    have hVY : AEMeasurable (fun ω' => J.restrict (fun t => Y ω' t)) P' :=
      aemeasurable_pi_iff.mpr fun t =>
        (continuous_eval_const (t : I)).measurable.aemeasurable.comp_aemeasurable hY
    calc
      μ (c ⁻¹' cylinder J S) =
          P ((fun ω => J.restrict (fun t => X ω t)) ⁻¹' S) := by
        change (P.map X) (c ⁻¹' cylinder J S) = _
        rw [Measure.map_apply_of_aemeasurable hX (hS.cylinder.preimage hc)]
        rfl
      _ = P' ((fun ω' => J.restrict (fun t => Y ω' t)) ⁻¹' S) := by
        have := congrArg (fun m : Measure (↑J → ℝ) => m S) (hfd J)
        simpa only [Measure.map_apply_of_aemeasurable hVX hS,
          Measure.map_apply_of_aemeasurable hVY hS] using this
      _ = ν (c ⁻¹' cylinder J S) := by
        change _ = (P'.map Y) (c ⁻¹' cylinder J S)
        rw [Measure.map_apply_of_aemeasurable hY (hS.cylinder.preimage hc)]
        rfl
  have huniv : μ Set.univ = ν Set.univ := by simp [μ, ν]
  exact ext_of_generate_finite Cyl hgen hpi hCyl huniv

/-- The Brownian bridge paths on two spaces have the same law. -/
theorem brownianBridge_law_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : NNReal → Ω → ℝ) (W' : NNReal → Ω' → ℝ)
    (hW : IsBrownianReal W P) (hW' : IsBrownianReal W' P')
    (hcont : ∀ ω, Continuous fun t => W t ω)
    (hcont' : ∀ ω', Continuous fun t => W' t ω') :
    P.map (fun ω => bridgePath W hcont ω) =
      P'.map (fun ω' => bridgePath W' hcont' ω') := by
  let B : Ω → C(I, ℝ) := fun ω => bridgePath W hcont ω
  let B' : Ω' → C(I, ℝ) := fun ω' => bridgePath W' hcont' ω'
  have hB : AEMeasurable B P := by
    exact LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (hW.toIsPreBrownianReal.aemeasurable (t : ℝ).toNNReal).sub
        ((hW.toIsPreBrownianReal.aemeasurable 1).const_mul (t : ℝ)))
      (fun ω => (B ω).continuous)
  have hB' : AEMeasurable B' P' := by
    exact LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (hW'.toIsPreBrownianReal.aemeasurable (t : ℝ).toNNReal).sub
        ((hW'.toIsPreBrownianReal.aemeasurable 1).const_mul (t : ℝ)))
      (fun ω' => (B' ω').continuous)
  refine continuousPath_map_eq_of_finDim_map_eq B B' hB hB' ?_
  intro J
  let τ : J → NNReal := fun t => (t : ℝ).toNNReal
  let K : Finset NNReal := Finset.univ.image τ ∪ {1}
  let kt : ∀ t : J, (↑K : Type) := fun t =>
    ⟨τ t, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))⟩
  let k1 : (↑K : Type) := ⟨1, Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))⟩
  let L : (↑K → ℝ) → (↑J → ℝ) := fun x t => x (kt t) - (t : ℝ) * x k1
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro t
    exact (measurable_pi_apply (kt t)).sub
      (measurable_const.mul (measurable_pi_apply k1))
  have hfd := brownian_finiteDim_map_eq W W' hW hW' K
  let X : Ω → (↑K → ℝ) := fun ω => K.restrict (W · ω)
  let X' : Ω' → (↑K → ℝ) := fun ω' => K.restrict (W' · ω')
  have hX : AEMeasurable X P := aemeasurable_pi_iff.mpr fun t =>
    hW.toIsPreBrownianReal.aemeasurable t
  have hX' : AEMeasurable X' P' := aemeasurable_pi_iff.mpr fun t =>
    hW'.toIsPreBrownianReal.aemeasurable t
  calc
    P.map (fun ω => J.restrict (fun t => B ω t)) = P.map (fun ω => L (X ω)) := by
      congr 1
    _ = (P.map X).map L := by
      symm
      exact AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hX
    _ = (P'.map X').map L := by rw [hfd]
    _ = P'.map (fun ω' => L (X' ω')) := by
      exact AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hX'
    _ = P'.map (fun ω' => J.restrict (fun t => B' ω' t)) := by
      congr 1

/-- The law of a Brownian excursion is unique, even when its defining Vervaat representation uses
different Brownian probability spaces. -/
theorem brownianExcursion_law_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (e : Ω → C(I, ℝ)) (e' : Ω' → C(I, ℝ))
    (he : IsBrownianExcursion e P) (he' : IsBrownianExcursion e' P') :
    P.map e = P'.map e' := by
  rcases he with ⟨Ω₁, mΩ₁, P₁, W₁, hc₁, _, hP₁, hW₁, he₁, hv₁, hl₁⟩
  rcases he' with ⟨Ω₂, mΩ₂, P₂, W₂, hc₂, _, hP₂, hW₂, he₂, hv₂, hl₂⟩
  let B₁ : Ω₁ → C(I, ℝ) := fun ω => bridgePath W₁ hc₁ ω
  let B₂ : Ω₂ → C(I, ℝ) := fun ω => bridgePath W₂ hc₂ ω
  have hB := brownianBridge_law_eq W₁ W₂ hW₁ hW₂ hc₁ hc₂
  have hB₁ : AEMeasurable B₁ P₁ := by
    exact LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (hW₁.toIsPreBrownianReal.aemeasurable (t : ℝ).toNNReal).sub
        ((hW₁.toIsPreBrownianReal.aemeasurable 1).const_mul (t : ℝ)))
      (fun ω => (B₁ ω).continuous)
  have hB₂ : AEMeasurable B₂ P₂ := by
    exact LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (hW₂.toIsPreBrownianReal.aemeasurable (t : ℝ).toNNReal).sub
        ((hW₂.toIsPreBrownianReal.aemeasurable 1).const_mul (t : ℝ)))
      (fun ω => (B₂ ω).continuous)
  have hV : P₁.map (fun ω => (vervaat (B₁ ω) : I → ℝ)) =
      P₂.map (fun ω' => (vervaat (B₂ ω') : I → ℝ)) := by
    calc
      P₁.map (fun ω => (vervaat (B₁ ω) : I → ℝ)) =
          (P₁.map B₁).map (fun f => (vervaat f : I → ℝ)) := by
            symm
            exact AEMeasurable.map_map_of_aemeasurable measurable_vervaat_raw.aemeasurable hB₁
      _ = (P₂.map B₂).map (fun f => (vervaat f : I → ℝ)) := by rw [hB]
      _ = P₂.map (fun ω' => (vervaat (B₂ ω') : I → ℝ)) :=
            AEMeasurable.map_map_of_aemeasurable measurable_vervaat_raw.aemeasurable hB₂
  have heC : AEMeasurable e P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (measurable_pi_apply t).aemeasurable.comp_aemeasurable he₁)
      (fun ω => (e ω).continuous)
  have heC' : AEMeasurable e' P' :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (measurable_pi_apply t).aemeasurable.comp_aemeasurable he₂)
      (fun ω' => (e' ω').continuous)
  apply LISPowerLaw.Proofs.Regularity.map_eq_of_raw_path_map_eq heC heC'
  calc
    P.map (fun ω => (e ω : I → ℝ)) = P₁.map (fun ω => (vervaat (B₁ ω) : I → ℝ)) := hl₁
    _ = P₂.map (fun ω' => (vervaat (B₂ ω') : I → ℝ)) := hV
    _ = P'.map (fun ω' => (e' ω' : I → ℝ)) := hl₂.symm

/-- Excursion/sign states have equal joint laws when their marginals agree and the path and signs
are independent on each probability space. -/
theorem excursionSign_law_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign)
    (he : IsBrownianExcursion e P) (he' : IsBrownianExcursion e' P')
    {μ : Measure (ℕ → Sign)}
    (hs : HasLaw s μ P) (hs' : HasLaw s' μ P')
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hes' : IndepFun (fun ω' t => e' ω' t) s' P') :
    P.map (fun ω => (e ω, s ω)) = P'.map (fun ω' => (e' ω', s' ω')) := by
  have heLaw := brownianExcursion_law_eq e e' he he'
  rcases he with ⟨Ωe, mΩe, Pe, We, hce, _, _, hWe, heRaw, _, _⟩
  rcases he' with ⟨Ωe', mΩe', Pe', We', hce', _, _, hWe', heRaw', _, _⟩
  have heMeas : AEMeasurable e P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (measurable_pi_apply t).aemeasurable.comp_aemeasurable heRaw)
      (fun ω => (e ω).continuous)
  have heMeas' : AEMeasurable e' P' :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
      (fun t => (measurable_pi_apply t).aemeasurable.comp_aemeasurable heRaw')
      (fun ω' => (e' ω').continuous)
  have hesC : IndepFun e s P := by
    change Indep ((inferInstance : MeasurableSpace C(I, ℝ)).comap e)
      ((inferInstance : MeasurableSpace (ℕ → Sign)).comap s) P
    rw [comap_continuousPath_eq_raw e]
    exact hes
  have hesC' : IndepFun e' s' P' := by
    change Indep ((inferInstance : MeasurableSpace C(I, ℝ)).comap e')
      ((inferInstance : MeasurableSpace (ℕ → Sign)).comap s') P'
    rw [comap_continuousPath_eq_raw e']
    exact hes'
  exact map_pair_eq_of_indepFun e s e' s' heMeas hs.aemeasurable heMeas' hs'.aemeasurable
    hesC hesC' heLaw (by rw [hs.map_eq, hs'.map_eq])

theorem measurable_sepPermutonPM_giry :
    Measurable LISPowerLaw.Setup.sepPermutonPM := by
  have hG : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I =>
      (z.2, LISPowerLaw.excPsi (⇑z.1.1) z.1.2 z.2) :=
    measurable_snd.prodMk LISPowerLaw.Setup.measurable_excPsi_joint
  have hmeasure : Measurable fun y : C(I, ℝ) × (ℕ → Sign) =>
      LISPowerLaw.sepPermuton (⇑y.1) y.2 := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hsect : Measurable fun y : C(I, ℝ) × (ℕ → Sign) =>
        volume {t : I | (t, LISPowerLaw.excPsi (⇑y.1) y.2 t) ∈ A} := by
      have hpre : MeasurableSet {z : (C(I, ℝ) × (ℕ → Sign)) × I |
          (z.2, LISPowerLaw.excPsi (⇑z.1.1) z.1.2 z.2) ∈ A} := hG hA
      exact measurable_measure_prodMk_left hpre
    have hEq : (fun y : C(I, ℝ) × (ℕ → Sign) =>
        (LISPowerLaw.sepPermuton (⇑y.1) y.2) A) =
        fun y : C(I, ℝ) × (ℕ → Sign) => (volume : Measure I)
          ({t : I | (t, LISPowerLaw.excPsi (⇑y.1) y.2 t) ∈ A} : Set I) := by
      funext y
      change ((volume : Measure I).map (fun t : I =>
        (t, LISPowerLaw.excPsi (⇑y.1) y.2 t))) A = _
      exact Measure.map_apply (hG.comp (measurable_prodMk_left (x := y))) hA
    rw [hEq]
    exact hsect
  have hPM : Measurable LISPowerLaw.Setup.sepPermutonPM := by
    change Measurable fun y : C(I, ℝ) × (ℕ → Sign) =>
      (⟨LISPowerLaw.sepPermuton (⇑y.1) y.2,
        by change IsProbabilityMeasure ((volume : Measure I).map fun t =>
          (t, LISPowerLaw.excPsi (⇑y.1) y.2 t)); infer_instance⟩ :
            ProbabilityMeasure (I × I))
    exact hmeasure.subtype_mk
  exact hPM

/-- Pushing equal excursion/sign-state laws through the Borel-measurable separable-permuton map
preserves equality of parameter laws. -/
theorem sepPermutonPM_law_eq_of_excursionSign_law {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (X : Ω → C(I, ℝ) × (ℕ → Sign)) (X' : Ω' → C(I, ℝ) × (ℕ → Sign))
    (hX : AEMeasurable X P) (hX' : AEMeasurable X' P')
    (hLaw : P.map X = P'.map X') :
    P.map (fun ω => LISPowerLaw.Setup.sepPermutonPM (X ω)) =
      P'.map (fun ω' => LISPowerLaw.Setup.sepPermutonPM (X' ω')) := by
  calc
    P.map (fun ω => LISPowerLaw.Setup.sepPermutonPM (X ω)) =
        (P.map X).map LISPowerLaw.Setup.sepPermutonPM := by
          symm
          exact AEMeasurable.map_map_of_aemeasurable
            measurable_sepPermutonPM_giry.aemeasurable hX
    _ = (P'.map X').map LISPowerLaw.Setup.sepPermutonPM := by rw [hLaw]
    _ = P'.map (fun ω' => LISPowerLaw.Setup.sepPermutonPM (X' ω')) := by
          exact AEMeasurable.map_map_of_aemeasurable
            measurable_sepPermutonPM_giry.aemeasurable hX'

/-- Almost sure equality of the underlying measures identifies the conditional parameter laws
once the excursion/sign states have equal laws. -/
theorem sepPermutonPM_law_eq_of_ae_underlying_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (X : Ω → C(I, ℝ) × (ℕ → Sign)) (X' : Ω' → C(I, ℝ) × (ℕ → Sign))
    (M : Ω → ProbabilityMeasure (I × I)) (M' : Ω' → ProbabilityMeasure (I × I))
    (hX : AEMeasurable X P) (hX' : AEMeasurable X' P')
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) =
      (LISPowerLaw.Setup.sepPermutonPM (X ω) : Measure (I × I)))
    (hM' : ∀ᵐ ω' ∂P', (M' ω' : Measure (I × I)) =
      (LISPowerLaw.Setup.sepPermutonPM (X' ω') : Measure (I × I)))
    (hLaw : P.map X = P'.map X') : P.map M = P'.map M' := by
  have hMfun : M =ᵐ[P] fun ω => LISPowerLaw.Setup.sepPermutonPM (X ω) := by
    filter_upwards [hM] with ω hω
    exact Subtype.ext hω
  have hM'fun : M' =ᵐ[P'] fun ω' => LISPowerLaw.Setup.sepPermutonPM (X' ω') := by
    filter_upwards [hM'] with ω' hω'
    exact Subtype.ext hω'
  calc
    P.map M = P.map (fun ω => LISPowerLaw.Setup.sepPermutonPM (X ω)) :=
      Measure.map_congr hMfun
    _ = P'.map (fun ω' => LISPowerLaw.Setup.sepPermutonPM (X' ω')) :=
      sepPermutonPM_law_eq_of_excursionSign_law X X' hX hX' hLaw
    _ = P'.map M' := (Measure.map_congr hM'fun).symm

end LISPowerLaw.Proofs.LawTransfer

end
