module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.DiscardTransfer
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.CellMeasurability.NotDiscarded
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2
public import LISPowerLaw.Frozen.D109_retainedIndices

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem iUnion_retained_balancedCells_subset_notDiscardedUpTo
    {n : ℕ} (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (u : Fin n → I) (K : Set (Fin n))
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    (⋃ j ∈ retainedIndices f w r u K k, balancedCell f w r (u j) k) ⊆
      {t : I | NotDiscardedUpTo f w (discardRuleOf f (u '' K)) r t k} := by
  intro t ht
  rcases Set.mem_iUnion.mp ht with ⟨j, ht⟩
  rcases Set.mem_iUnion.mp ht with ⟨hj, hcell⟩
  exact notDiscardedUpTo_discardRuleOf_of_mem_balancedCell f hf w (u '' K) r
    hcell hj


theorem volume_iUnion_retained_balancedCells_le_notDiscardedUpTo
    {n : ℕ} (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (u : Fin n → I) (K : Set (Fin n))
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    volume (⋃ j ∈ retainedIndices f w r u K k, balancedCell f w r (u j) k) ≤
      volume {t : I | NotDiscardedUpTo f w (discardRuleOf f (u '' K)) r t k} := by
  exact measure_mono
    (iUnion_retained_balancedCells_subset_notDiscardedUpTo f hf w u K r k)


theorem prob_event_eq_lintegral_sections_of_indep_uniform
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (U : Ω → I)
    (hX : AEMeasurable X P) (hU : HasLaw U (volume : Measure I) P)
    (hInd : IndepFun X U P) (A : Set (α × I)) (hA : MeasurableSet A) :
    P {ω | (X ω, U ω) ∈ A} =
      ∫⁻ x, volume {t : I | (x, t) ∈ A} ∂P.map X := by
  let pair : Ω → α × I := fun ω => (X ω, U ω)
  have hpair : P.map pair = (P.map X).prod (volume : Measure I) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX hU.aemeasurable] at hInd
    rw [hInd, hU.map_eq]
  calc
    P {ω | (X ω, U ω) ∈ A} = P.map pair A := by
      rw [Measure.map_apply_of_aemeasurable (hX.prodMk hU.aemeasurable) hA]
      rfl
    _ = (P.map X).prod (volume : Measure I) A := by rw [hpair]
    _ = ∫⁻ x, volume {t : I | (x, t) ∈ A} ∂P.map X := by
      rw [Measure.prod_apply hA]
      rfl


theorem lintegral_sections_eq_prob_event_of_indep_uniform
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α) (U : Ω → I)
    (hX : AEMeasurable X P) (hU : HasLaw U (volume : Measure I) P)
    (hInd : IndepFun X U P) (A : Set (α × I)) (hA : MeasurableSet A) :
    ∫⁻ ω, volume {t : I | (X ω, t) ∈ A} ∂P =
      P {ω | (X ω, U ω) ∈ A} := by
  let sectionVolume : α → ℝ≥0∞ := fun x => volume {t : I | (x, t) ∈ A}
  have hsection : Measurable sectionVolume := by
    exact measurable_measure_prodMk_left hA
  calc
    ∫⁻ ω, volume {t : I | (X ω, t) ∈ A} ∂P =
        ∫⁻ x, sectionVolume x ∂P.map X := by
          exact (MeasureTheory.lintegral_map' hsection.aemeasurable hX).symm
    _ = P {ω | (X ω, U ω) ∈ A} :=
      (prob_event_eq_lintegral_sections_of_indep_uniform P X U hX hU hInd A hA).symm


theorem lintegral_retained_balancedCells_le_notDiscardedUpTo
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (n k : ℕ) (K : Ω → Set (Fin n))
    (r : Set.Ioo (1 / 2 : ℝ) 1) :
    ∫⁻ ω, volume (⋃ j ∈ retainedIndices (e ω) (s ω) r
        (fun i : Fin n => U i ω) (K ω) k,
          balancedCell (e ω) (s ω) r (U j ω) k) ∂P ≤
      ∫⁻ ω, volume {t : I | NotDiscardedUpTo (e ω) (s ω)
        (discardRuleOf (e ω) ((fun i : Fin n => U i ω) '' (K ω)))
        r t k} ∂P := by
  have hprops := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  refine lintegral_mono_ae ?_
  filter_upwards [hprops] with ω hω
  exact volume_iUnion_retained_balancedCells_le_notDiscardedUpTo (e ω) hω
    (s ω) (fun i : Fin n => U i ω) (K ω) r k


theorem exists_measurable_factor_set_fin
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n : ℕ} (X : Ω → α) (K : Ω → Set (Fin n))
    (hK : ∀ S : Set (Fin n),
      MeasurableSet[MeasurableSpace.comap X (inferInstance : MeasurableSpace α)] {ω | K ω = S}) :
    ∃ κ : α → Set (Fin n), Measurable κ ∧ ∀ ω, K ω = κ (X ω) := by
  classical
  have hMem (i : Fin n) :
      MeasurableSet[MeasurableSpace.comap X (inferInstance : MeasurableSpace α)] {ω | i ∈ K ω} := by
    rw [show {ω | i ∈ K ω} = ⋃ S : Set (Fin n),
        if i ∈ S then {ω | K ω = S} else ∅ by
      ext ω
      simp]
    exact MeasurableSet.iUnion fun S => by
      split_ifs with hi
      · exact hK S
      · exact (MeasurableSpace.comap X (inferInstance : MeasurableSpace α)).measurableSet_empty
  have hBase (i : Fin n) :
      ∃ B : Set α, MeasurableSet B ∧ X ⁻¹' B = {ω | i ∈ K ω} :=
    MeasurableSpace.measurableSet_comap.mp (hMem i)
  let B : Fin n → Set α := fun i => Classical.choose (hBase i)
  have hB (i : Fin n) : MeasurableSet (B i) ∧ X ⁻¹' B i = {ω | i ∈ K ω} :=
    Classical.choose_spec (hBase i)
  let κ : α → Set (Fin n) := fun x => {i | x ∈ B i}
  have hκ : Measurable κ := by
    dsimp [κ]
    have hpred : Measurable (fun x : α => fun i : Fin n => x ∈ B i) :=
      measurable_pi_iff.2 fun i => measurable_to_prop (by simpa using hB i |>.1)
    exact measurable_setOfPred.comp hpred
  refine ⟨κ, hκ, ?_⟩
  intro ω
  ext i
  change (i ∈ K ω) ↔ X ω ∈ B i
  rw [← Set.mem_preimage]
  rw [hB i |>.2]
  rfl




private theorem indepFun_prod_factor
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}
    [IsProbabilityMeasure P] (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hz : AEMeasurable z P)
    (hX : IndepFun x (fun ω => (y ω, z ω)) P) (hYZ : IndepFun y z P) :
    IndepFun (fun ω => (x ω, y ω)) z P := by
  let μX := P.map x
  let μY := P.map y
  let μZ := P.map z
  have hmapXPair : P.map (fun ω => (x ω, (y ω, z ω))) = μX.prod (μY.prod μZ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hx (hy.prodMk hz)] at hX
    rw [hX, (indepFun_iff_map_prod_eq_prod_map_map hy hz).1 hYZ]
  have hmapTriple : P.map (fun ω => ((x ω, y ω), z ω)) = (μX.prod μY).prod μZ := by
    calc
      P.map (fun ω => ((x ω, y ω), z ω)) =
          Measure.map MeasurableEquiv.prodAssoc.symm
            (P.map (fun ω => (x ω, (y ω, z ω)))) := by
        have hfun : (fun ω => ((x ω, y ω), z ω)) =
            MeasurableEquiv.prodAssoc.symm ∘ (fun ω => (x ω, (y ω, z ω))) := by
          funext ω
          rfl
        rw [hfun]
        rw [← MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable.map_map_of_aemeasurable
          (hx.prodMk (hy.prodMk hz))]
      _ = Measure.map MeasurableEquiv.prodAssoc.symm (μX.prod (μY.prod μZ)) := by
        rw [hmapXPair]
      _ = (μX.prod μY).prod μZ := by
        have hassoc : Measure.map MeasurableEquiv.prodAssoc ((μX.prod μY).prod μZ) =
            μX.prod (μY.prod μZ) := Measure.prodAssoc_prod
        rw [← hassoc, MeasurableEquiv.map_symm_map]
  have hmapXY : P.map (fun ω => (x ω, y ω)) = μX.prod μY := by
    have hproj : P.map (fun ω => (x ω, y ω)) =
        Measure.map Prod.fst (P.map (fun ω => ((x ω, y ω), z ω))) := by
      have hfun : (fun ω => (x ω, y ω)) =
          Prod.fst ∘ (fun ω => ((x ω, y ω), z ω)) := by
        funext ω
        rfl
      rw [hfun]
      rw [← measurable_fst.aemeasurable.map_map_of_aemeasurable ((hx.prodMk hy).prodMk hz)]
    rw [hproj, hmapTriple, Measure.map_fst_prod, measure_univ, one_smul]
  have hmapZ : P.map z = μZ := rfl
  apply (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2
  rw [hmapTriple, hmapXY, hmapZ]

theorem sample_prefix_indep_next
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {α : Type*} [MeasurableSpace α] (state : Ω → α) (U : Ω → ℕ → I)
    [IsProbabilityMeasure P] (hstate : AEMeasurable state P) (hU : HasLaw U (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hStateU : IndepFun state U P) (n : ℕ) :
    IndepFun (fun ω => (state ω, fun i : Fin n => U ω i.val)) (fun ω => U ω n) P := by
  classical
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  let pref : (ℕ → I) → Fin n → I := fun u i => u i.val
  let coord : (ℕ → I) → I := fun u => u n
  have hprefMeas : Measurable pref := measurable_pi_iff.2 fun i => measurable_pi_apply i.val
  have hcoordMeas : Measurable coord := measurable_pi_apply n
  have hcoordInd : iIndepFun (fun i (u : ℕ → I) => u i) μ :=
    iIndepFun_infinitePi (X := fun _ (x : I) => x) (by fun_prop)
  let S : Set ℕ := Set.Iio n
  let T : Set ℕ := {n}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hi hni
    simp only [T, Set.mem_singleton_iff] at hni
    change i < n at hi
    subst i
    exact (lt_irrefl n) hi
  let resS : (S → I) → Fin n → I := fun a i => a ⟨i.val, i.is_lt⟩
  let resT : (T → I) → I := fun a => a ⟨n, Set.mem_singleton n⟩
  have hSetInd := hcoordInd.indepFun_set S T hST (fun i => measurable_pi_apply (i : ℕ))
  have hresS : Measurable resS := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hresT : Measurable resT := measurable_pi_apply _
  have hPiInd : IndepFun pref coord μ := by
    have h := hSetInd.comp hresS hresT
    change IndepFun (resS ∘ (fun u (i : S) => u i))
      (resT ∘ (fun u (i : T) => u i)) μ at h
    have hleft : resS ∘ (fun u (i : S) => u i) = pref := by
      funext u
      funext i
      rfl
    have hright : resT ∘ (fun u (i : T) => u i) = coord := by
      funext u
      rfl
    rw [hleft, hright] at h
    exact h
  let pairPi : (ℕ → I) → (Fin n → I) × I := fun u => (pref u, coord u)
  have hpairMeas : Measurable pairPi := hprefMeas.prodMk hcoordMeas
  have hPairPi : HasLaw pairPi (μ.map pairPi) μ := hasLaw_map hpairMeas.aemeasurable
  have hPrefixPi : HasLaw pref (μ.map pref) μ := hasLaw_map hprefMeas.aemeasurable
  have hCoordPi : HasLaw coord (μ.map coord) μ := hasLaw_map hcoordMeas.aemeasurable
  have hPairP : HasLaw (fun ω => (pref (U ω), coord (U ω))) (μ.map pairPi) P := by
    have h := hPairPi.comp hU
    change HasLaw (fun ω => (pref (U ω), coord (U ω))) (μ.map pairPi) P at h
    exact h
  have hPrefixP : HasLaw (fun ω => pref (U ω)) (μ.map pref) P := hPrefixPi.comp hU
  have hCoordP : HasLaw (fun ω => coord (U ω)) (μ.map coord) P := hCoordPi.comp hU
  have hpiEq : μ.map pairPi = (μ.map pref).prod (μ.map coord) :=
    (indepFun_iff_map_prod_eq_prod_map_map hprefMeas.aemeasurable
      hcoordMeas.aemeasurable).1 hPiInd
  have hPrefixCoord : IndepFun (fun ω => pref (U ω)) (coord ∘ U) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hPrefixP.aemeasurable hCoordP.aemeasurable).2
    rw [show P.map (fun ω => (pref (U ω), coord (U ω))) = μ.map pairPi by
      simpa only [pairPi, Function.comp_apply] using hPairP.map_eq]
    rw [hpiEq]
    rw [← hPrefixP.map_eq, ← hCoordP.map_eq]
  have hPairState : IndepFun state (fun ω => (pref (U ω), U ω n)) P := by
    have hmap : Measurable fun u : ℕ → I => (pref u, coord u) := hprefMeas.prodMk hcoordMeas
    have h := hStateU.comp measurable_id hmap
    change IndepFun state (fun ω => (pref (U ω), U ω n)) P at h
    exact h
  have hstateAEM : AEMeasurable state P := hstate
  have hprefixAEM : AEMeasurable (fun ω => pref (U ω)) P :=
    hprefMeas.aemeasurable.comp_aemeasurable hU.aemeasurable
  have hnextAEM : AEMeasurable (fun ω => U ω n) P := hU.aemeasurable.eval n
  have hcombined := indepFun_prod_factor state (fun ω => pref (U ω))
    (fun ω => U ω n) hstateAEM hprefixAEM hnextAEM hPairState hPrefixCoord
  have hmapPrefix : (fun ω => (state ω, fun i : Fin n => U ω i.val)) =
      (fun ω => (state ω, pref (U ω))) := by
    funext ω
    rfl
  rw [hmapPrefix]
  simpa only [Function.comp_apply] using hcombined



theorem exists_measurable_factor_sample_kernel
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ))
    (s : Ω → ℕ → Sign) (U : Ω → ℕ → I) (n : ℕ)
    (K : Ω → Set (Fin n))
    (hK_meas : ∀ S : Set (Fin n), MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U ω i.val)) inferInstance]
      {ω | K ω = S}) :
    ∃ κ : C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n),
      Measurable κ ∧ ∀ ω, K ω = κ (e ω, (s ω, fun i : Fin n => U ω i.val)) := by
  classical
  let raw : Ω → (I → ℝ) × (ℕ → Sign) × (Fin n → I) := fun ω =>
    ((fun t => e ω t), s ω, fun i : Fin n => U ω i.val)
  let state : Ω → C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) := fun ω =>
    (e ω, (s ω, fun i : Fin n => U ω i.val))
  let rawOfState : C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) →
      (I → ℝ) × (ℕ → Sign) × (Fin n → I) := fun z =>
    ((fun t => z.1 t), z.2.1, z.2.2)
  have hpath : Measurable (fun f : C(I, ℝ) => fun t : I => f t) :=
    measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  have hrawOfState : Measurable rawOfState := by
    dsimp [rawOfState]
    apply (hpath.comp measurable_fst).prodMk
    exact (measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)
  have hrawEq : raw = rawOfState ∘ state := by
    funext ω
    rfl
  have hK_state (S : Set (Fin n)) :
      MeasurableSet[MeasurableSpace.comap state inferInstance] {ω | K ω = S} := by
    obtain ⟨A, hA, hApre⟩ := MeasurableSpace.measurableSet_comap.mp (hK_meas S)
    refine MeasurableSpace.measurableSet_comap.mpr ⟨rawOfState ⁻¹' A,
      hA.preimage hrawOfState, ?_⟩
    calc
      state ⁻¹' rawOfState ⁻¹' A = (rawOfState ∘ state) ⁻¹' A := by
        ext ω
        rfl
      _ = raw ⁻¹' A := by rw [← hrawEq]
      _ = {ω | K ω = S} := hApre
  obtain ⟨κ, hκ, hfactor⟩ := exists_measurable_factor_set_fin state K hK_state
  refine ⟨κ, hκ, ?_⟩
  intro ω
  simpa [state] using hfactor ω


theorem measurableSet_notDiscardedUpTo_of_measurable_sample_kernel
    {n : ℕ} (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ)
    (κ : C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n))
    (hκ : Measurable κ) :
    MeasurableSet {q : (C(I, ℝ) × ((ℕ → Sign) × (Fin n → I))) × I |
      NotDiscardedUpTo q.1.1 q.1.2.1
        (discardRuleOf q.1.1 (q.1.2.2 '' κ q.1)) r q.2 k} := by
  classical
  let fixed (S : Set (Fin n)) : Set ((C(I, ℝ) × ((ℕ → Sign) × (Fin n → I))) × I) :=
    {q | NotDiscardedUpTo q.1.1 q.1.2.1
      (discardRuleOf q.1.1 (q.1.2.2 '' S)) r q.2 k}
  have hfixed (S : Set (Fin n)) : MeasurableSet (fixed S) := by
    let pack : ((C(I, ℝ) × ((ℕ → Sign) × (Fin n → I))) × I) →
        C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I :=
      fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
    have hpack : Measurable pack := by fun_prop
    have hmeas := LISPowerLaw.Proofs.CellMeasurability.measurableSet_notDiscardedUpTo_discardRuleOf
      r k n S
    exact hmeas.preimage hpack
  have hfiber (S : Set (Fin n)) : MeasurableSet
      {q : (C(I, ℝ) × ((ℕ → Sign) × (Fin n → I))) × I | κ q.1 = S} := by
    exact (measurableSet_singleton S).preimage (hκ.comp measurable_fst)
  have heq : {q : (C(I, ℝ) × ((ℕ → Sign) × (Fin n → I))) × I |
      NotDiscardedUpTo q.1.1 q.1.2.1
        (discardRuleOf q.1.1 (q.1.2.2 '' κ q.1)) r q.2 k} =
      ⋃ S : Set (Fin n), {q | κ q.1 = S} ∩ fixed S := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, fixed]
    constructor
    · intro h
      exact ⟨κ q.1, rfl, h⟩
    · rintro ⟨S, hS, h⟩
      rw [hS]
      exact h
  rw [heq]
  exact MeasurableSet.iUnion fun S => (hfiber S).inter (hfixed S)
theorem step3_expected_length (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P)
    (K : (n : ℕ) → Ω → Set (Fin n))
    (hK_meas : ∀ (n : ℕ) (S : Set (Fin n)), MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U i.val ω)) inferInstance]
      {ω | K n ω = S})
    (r : Set.Ioo (1 / 2 : ℝ) 1) (n k : ℕ) :
    ∫⁻ ω, volume (⋃ j ∈ retainedIndices (e ω) (s ω) r
        (fun i : Fin n => U i.val ω) (K n ω) k,
        balancedCell (e ω) (s ω) r (U j.val ω) k) ∂P ≤
      P {ω | NotDiscardedUpTo (e ω) (s ω)
        (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω))
        r (U n ω) k} := by
  classical
  let _ := p
  let _ := hp0
  let _ := hp1
  let _ := hs
  let _ := hes
  let Ufun : Ω → ℕ → I := fun ω i => U i ω
  let u : Ω → Fin n → I := fun ω i => Ufun ω i.val
  let pathSigns : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  have hpath : Measurable e := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he_meas
  have hstateAEM : AEMeasurable pathSigns P := hpath.aemeasurable.prodMk hs.aemeasurable
  have hrawInd : IndepFun pathSigns Ufun P := by
    have h := LISPowerLaw.Proofs.Lemma22.indepFun_continuousMap_of_coe e s U hU_ind
    change IndepFun pathSigns Ufun P at h
    exact h
  have hprefixInd := sample_prefix_indep_next P pathSigns Ufun
    hstateAEM hU hrawInd n
  let state : Ω → C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) :=
    fun ω => (e ω, (s ω, u ω))
  have hstateInd : IndepFun state (fun ω => U n ω) P := by
    have h := hprefixInd.comp MeasurableEquiv.prodAssoc.measurable measurable_id
    change IndepFun (fun ω => (e ω, (s ω, u ω))) (fun ω => U n ω) P at h
    exact h
  obtain ⟨κ, hκ, hfactor⟩ := exists_measurable_factor_sample_kernel e s Ufun n (K n)
    (fun S => hK_meas n S)
  let A : Set ((C(I, ℝ) × ((ℕ → Sign) × (Fin n → I))) × I) :=
    {q | NotDiscardedUpTo q.1.1 q.1.2.1
      (discardRuleOf q.1.1 (q.1.2.2 '' κ q.1)) r q.2 k}
  have hA : MeasurableSet A :=
    measurableSet_notDiscardedUpTo_of_measurable_sample_kernel r k κ hκ
  have huAEM : AEMeasurable u P := by
    have huMeas : Measurable (fun v : ℕ → I => fun i : Fin n => v i.val) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.val
    exact huMeas.aemeasurable.comp_aemeasurable hU.aemeasurable
  have hstateAEM' : AEMeasurable state P := by
    have hleft : AEMeasurable (fun ω => (pathSigns ω, u ω)) P :=
      hstateAEM.prodMk huAEM
    have hassoc := MeasurableEquiv.prodAssoc.measurable.aemeasurable.comp_aemeasurable hleft
    change AEMeasurable (fun ω => (e ω, (s ω, u ω))) P at hassoc
    exact hassoc
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hEval : HasLaw (fun v : ℕ → I => v n) (volume : Measure I) μ := by
    exact ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hUn : HasLaw (fun ω => Ufun ω n) (volume : Measure I) P := hEval.comp hU
  have hSurvivor :
      ∫⁻ ω, volume {t : I | (state ω, t) ∈ A} ∂P =
        P {ω | (state ω, Ufun ω n) ∈ A} :=
    lintegral_sections_eq_prob_event_of_indep_uniform P state (fun ω => Ufun ω n)
      hstateAEM' hUn hstateInd A hA
  have hPathBound := lintegral_retained_balancedCells_le_notDiscardedUpTo P e s U
    he_meas he n k (K n) r
  calc
    ∫⁻ ω, volume (⋃ j ∈ retainedIndices (e ω) (s ω) r
        (fun i : Fin n => U i.val ω) (K n ω) k,
        balancedCell (e ω) (s ω) r (U j.val ω) k) ∂P ≤
      ∫⁻ ω, volume {t : I | NotDiscardedUpTo (e ω) (s ω)
        (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r t k} ∂P := hPathBound
    _ = P {ω | NotDiscardedUpTo (e ω) (s ω)
        (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r (U n ω) k} := by
      have hSectionEq (ω : Ω) :
          {t : I | NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r t k} =
          {t : I | (state ω, t) ∈ A} := by
        ext t
        change NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r t k ↔
          NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' κ (state ω))) r t k
        rw [hfactor ω]
      have hEventEq :
          {ω | NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r (U n ω) k} =
          {ω | (state ω, Ufun ω n) ∈ A} := by
        ext ω
        change NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r (U n ω) k ↔
          NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' κ (state ω))) r (Ufun ω n) k
        rw [hfactor ω]
      calc
        ∫⁻ ω, volume {t : I | NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r t k} ∂P =
          ∫⁻ ω, volume {t : I | (state ω, t) ∈ A} ∂P := by
            apply lintegral_congr_ae
            filter_upwards [] with ω
            rw [hSectionEq ω]
        _ = P {ω | (state ω, Ufun ω n) ∈ A} := hSurvivor
        _ = P {ω | NotDiscardedUpTo (e ω) (s ω)
            (discardRuleOf (e ω) ((fun i : Fin n => U i.val ω) '' K n ω)) r (U n ω) k} := by
              rw [← hEventEq]

end LISPowerLaw.Proofs.BalancedCells

end
