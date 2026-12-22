module

public import LISPowerLaw.Proofs.BalancedPoisson.ConditionalBounds
public import LISPowerLaw.Proofs.GateStatements.W3
public import LISPowerLaw.Proofs.CellMeasurability.DiscardRule
public import LISPowerLaw.Proofs.CellMeasurability.NotDiscarded
public import LISPowerLaw.Proofs.Regularity.Measurability
public import LISPowerLaw.Proofs.BalancedCells.DiscardRule
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

universe u

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem prefix_indepFun_coordinate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P) (n : ℕ) :
    IndepFun (fun ω => fun i : Fin n => U i ω) (fun ω => U n ω) P := by
  have hUi (i : ℕ) : HasLaw (fun ω => U i ω) (volume : Measure I) P := by
    refine ⟨hU.aemeasurable.eval i, ?_⟩
    calc
      P.map (fun ω => U i ω) =
          (P.map (fun ω j => U j ω)).map (fun v => v i) := by
            simpa only [Function.comp_def] using
              ((measurable_pi_apply i).aemeasurable.map_map_of_aemeasurable
                hU.aemeasurable).symm
      _ = (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map
          (fun v => v i) := by rw [hU.map_eq]
      _ = volume := by
        simpa using (Measure.infinitePi_map_eval
          (μ := fun _ : ℕ => (volume : Measure I)) i)
  have hcoord : iIndepFun (fun i : ℕ => fun ω => U i ω) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hUi hU.aemeasurable).2 hU
  have hfinite := hcoord.indepFun_finset₀ (Finset.range n) {n}
    (Finset.disjoint_singleton_right.mpr (by simp)) (fun i => (hUi i).aemeasurable)
  let toPrefix : (↥(Finset.range n) → I) → (Fin n → I) :=
    fun v i => v ⟨i, by simp⟩
  let toCoordinate : (↥({n} : Finset ℕ) → I) → I := fun v => v ⟨n, by simp⟩
  have hmPrefix : Measurable toPrefix := by fun_prop
  have hmCoordinate : Measurable toCoordinate := by fun_prop
  have hcomp := hfinite.comp hmPrefix hmCoordinate
  convert hcomp using 1 <;> ext ω <;> simp [toPrefix, toCoordinate]

theorem prefix_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) => U i ω)
      (Measure.pi fun _ : Fin n => (volume : Measure I)) P := by
  have hUi (i : ℕ) : HasLaw (fun ω => U i ω) (volume : Measure I) P := by
    refine ⟨hU.aemeasurable.eval i, ?_⟩
    calc
      P.map (fun ω => U i ω) = (P.map (fun ω j => U j ω)).map (fun v => v i) := by
        simpa only [Function.comp_def] using
          ((measurable_pi_apply i).aemeasurable.map_map_of_aemeasurable hU.aemeasurable).symm
      _ = (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map (fun v => v i) := by
        rw [hU.map_eq]
      _ = volume := by
        simpa using (Measure.infinitePi_map_eval
          (μ := fun _ : ℕ => (volume : Measure I)) i)
  have hcoord : iIndepFun (fun i : ℕ => fun ω => U i ω) P := by
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hUi hU.aemeasurable).2 hU
  let f : Fin n → Ω → I := fun i ω => U (i : ℕ) ω
  have hf : iIndepFun f P := iIndepFun.precomp
    (g := fun i : Fin n => (i : ℕ)) (by intro i j hij; exact Fin.ext hij) hcoord
  exact iIndepFun.hasLaw_pi (fun i : Fin n => hUi i) hf
theorem indepFun_left_prodMk_of_indepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P) (hZm : AEMeasurable Z P)
    (hXZ : IndepFun X (fun ω => (Y ω, Z ω)) P) (hYZ : IndepFun Y Z P) :
    IndepFun Y (fun ω => (X ω, Z ω)) P := by
  let e : α × (β × γ) → β × (α × γ) := fun q => (q.2.1, (q.1, q.2.2))
  have he : Measurable e := by fun_prop
  have hXZmap := hXZ.map_prod_eq_prod_map_map hXm ((hYm.prodMk hZm))
  have hYZmap := hYZ.map_prod_eq_prod_map_map hYm hZm
  have htriple : P.map (fun ω => (X ω, (Y ω, Z ω))) =
      (P.map X).prod ((P.map Y).prod (P.map Z)) := by
    rw [hXZmap, hYZmap]
  have hPerm : Measure.map e ((P.map X).prod ((P.map Y).prod (P.map Z))) =
      (P.map Y).prod ((P.map X).prod (P.map Z)) := by
    have hAssoc : Measure.map MeasurableEquiv.prodAssoc.symm
        ((P.map X).prod ((P.map Y).prod (P.map Z))) =
          ((P.map X).prod (P.map Y)).prod (P.map Z) := by
      have h := congrArg (Measure.map MeasurableEquiv.prodAssoc.symm)
        (Measure.prodAssoc_prod (μ := P.map X) (ν := P.map Y) (τ := P.map Z))
      simpa using h.symm
    have hSwap : Measure.map Prod.swap
        ((P.map X).prod (P.map Y)) = (P.map Y).prod (P.map X) := by
      exact Measure.prod_swap
    have hMiddle : Measure.map (fun q : (α × β) × γ => (q.1.swap, q.2))
        (((P.map X).prod (P.map Y)).prod (P.map Z)) =
          (Measure.map Prod.swap ((P.map X).prod (P.map Y))).prod (P.map Z) := by
      change Measure.map (Prod.map Prod.swap id) _ = _
      rw [← Measure.map_prod_map]
      simp only [Measure.map_id]
      all_goals fun_prop
    have heq : e = (MeasurableEquiv.prodAssoc ∘
        (fun q : (α × β) × γ => (q.1.swap, q.2)) ∘
        MeasurableEquiv.prodAssoc.symm) := by
      funext q
      rfl
    calc
      _ = Measure.map MeasurableEquiv.prodAssoc
            (Measure.map (fun q : (α × β) × γ => (q.1.swap, q.2))
              (Measure.map MeasurableEquiv.prodAssoc.symm
                ((P.map X).prod ((P.map Y).prod (P.map Z))))) := by
              rw [heq]
              rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
              rw [← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.symm.measurable]
      _ = Measure.map MeasurableEquiv.prodAssoc
            (Measure.map (fun q : (α × β) × γ => (q.1.swap, q.2))
              (((P.map X).prod (P.map Y)).prod (P.map Z))) := by
              rw [hAssoc]
      _ = Measure.map MeasurableEquiv.prodAssoc
            ((Measure.map Prod.swap ((P.map X).prod (P.map Y))).prod (P.map Z)) := by
              rw [hMiddle]
      _ = (P.map Y).prod ((P.map X).prod (P.map Z)) := by
              rw [hSwap]
              simpa only [Measure.map_id] using
                (Measure.prodAssoc_prod (μ := P.map Y) (ν := P.map X) (τ := P.map Z))
  apply (indepFun_iff_map_prod_eq_prod_map_map hYm (hXm.prodMk hZm)).2
  calc
    P.map (fun ω => (Y ω, (X ω, Z ω))) =
        Measure.map e (P.map (fun ω => (X ω, (Y ω, Z ω)))) := by
          have he' : AEMeasurable e (P.map (fun ω => (X ω, (Y ω, Z ω)))) :=
            he.aemeasurable
          rw [he'.map_map_of_aemeasurable
            (hXm.prodMk (hYm.prodMk hZm))]
          congr 1
    _ = Measure.map e ((P.map X).prod ((P.map Y).prod (P.map Z))) := by rw [htriple]
    _ = (P.map Y).prod ((P.map X).prod (P.map Z)) := hPerm
    _ = (P.map Y).prod (P.map (fun ω => (X ω, Z ω))) := by
      have hXZ' := hXZ.comp measurable_id measurable_snd
      rw [hXZ'.map_prod_eq_prod_map_map hXm hZm]
set_option linter.style.haveILetI false in
theorem measurableSet_mem_discardRuleOf_prefix_factor {Ω : Type*}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (n : ℕ)
    (κ : (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n))
    (hκ : Measurable κ) (v : Fin n → I) :
    MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈
        discardRuleOf (e q.1) (v '' κ ((fun t => e q.1 t), (s q.1, v))) q.2.1} := by
  classical
  letI : Finite (Set (Fin n)) := Finite.of_injective
    (fun S : Set (Fin n) => fun i => decide (i ∈ S)) (by
      intro S T hST
      ext i
      have hmem := congrFun hST i
      simpa using hmem)
  haveI : Countable (Set (Fin n)) := inferInstance
  let mΩ : MeasurableSpace Ω := MeasurableSpace.comap
    (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance
  have hraw : Measurable[mΩ] (fun ω t => e ω t) :=
    measurable_fst.comp (comap_measurable _)
  have hs : Measurable[mΩ] (fun ω => s ω) :=
    measurable_snd.comp (comap_measurable _)
  have hpath' : Measurable[mΩ] e := by
    exact ContinuousMap.measurable_iff_eval.mpr
      (fun t => (measurable_pi_apply t).comp hraw)
  have hraw' : Measurable[mΩ] (fun ω t => e ω t) :=
    measurable_pi_iff.2 (fun t =>
      continuous_eval.measurable.comp (hpath'.prodMk measurable_const))
  have hF : Measurable[mΩ]
      (fun ω => ((fun t => e ω t), (s ω, v))) := by
    exact hraw'.prodMk (hs.prodMk measurable_const)
  have hκF : Measurable[mΩ]
      (fun ω => κ ((fun t => e ω t), (s ω, v))) := hκ.comp hF
  let Q : Ω × (I × I) → C(I, ℝ) × (Fin n → I) × I × I :=
    fun q => (e q.1, v, q.2.1, q.2.2)
  have hq1 : Measurable[(mΩ.prod inferInstance)]
      (fun q : Ω × (I × I) => q.1) := measurable_fst
  have hq21 : Measurable[(mΩ.prod inferInstance)]
      (fun q : Ω × (I × I) => q.2.1) := measurable_fst.comp measurable_snd
  have hq22 : Measurable[(mΩ.prod inferInstance)]
      (fun q : Ω × (I × I) => q.2.2) := measurable_snd.comp measurable_snd
  have hQ : Measurable[(mΩ.prod inferInstance)] Q := by
    exact (hpath'.comp hq1).prodMk (measurable_const.prodMk (hq21.prodMk hq22))
  let B (S : Set (Fin n)) : Set (Ω × (I × I)) :=
    {q | κ ((fun t => e q.1 t), (s q.1, v)) = S}
  let D (S : Set (Fin n)) : Set (Ω × (I × I)) :=
    {q | q.2.2 ∈ discardRuleOf (e q.1) (v '' S) q.2.1}
  have hB (S : Set (Fin n)) :
      MeasurableSet[mΩ.prod inferInstance] (B S) :=
    (measurableSet_singleton S).preimage (hκF.comp measurable_fst)
  have hD (S : Set (Fin n)) :
      MeasurableSet[mΩ.prod inferInstance] (D S) := by
    exact (LISPowerLaw.Proofs.CellMeasurability.measurableSet_mem_discardRuleOf n S)
      |>.preimage hQ
  have hEq : {q : Ω × (I × I) | q.2.2 ∈
      discardRuleOf (e q.1) (v '' κ ((fun t => e q.1 t), (s q.1, v))) q.2.1} =
      ⋃ S : Set (Fin n), B S ∩ D S := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, B, D]
    constructor
    · intro h
      exact ⟨κ ((fun t => e q.1 t), (s q.1, v)), rfl, h⟩
    · rintro ⟨S, hS, hmem⟩
      simpa [hS] using hmem
  rw [hEq]
  exact MeasurableSet.iUnion fun S => (hB S).inter (hD S)

set_option linter.style.haveILetI false in
theorem step3_conditional_key_estimate_factor_K {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (K : (n : ℕ) → Ω → Set (Fin n))
    (hK_meas : ∀ (n : ℕ) (S : Set (Fin n)), MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U i ω)) inferInstance]
      {ω | K n ω = S}) (n : ℕ) :
    ∃ κ : (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n),
      Measurable κ ∧ ∀ ω,
        K n ω = κ ((fun t => e ω t), (s ω, fun i => U i ω)) := by
  classical
  letI : Finite (Set (Fin n)) := Finite.of_injective
    (fun S : Set (Fin n) => fun i => decide (i ∈ S)) (by
      intro S T hST
      ext i
      have hmem := congrFun hST i
      simpa using hmem)
  haveI : Countable (Set (Fin n)) := inferInstance
  let X : Ω → (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) :=
    fun ω => ((fun t => e ω t), (s ω, fun i => U i ω))
  have hK : Measurable[MeasurableSpace.comap X inferInstance] (K n) := by
    exact @measurable_to_countable' (Set (Fin n)) Ω inferInstance inferInstance
      (MeasurableSpace.comap X inferInstance) (K n) (fun S => by
        simpa only [Set.preimage, Set.mem_singleton_iff] using hK_meas n S)
  obtain ⟨κ, hκ, hκeq⟩ := hK.exists_eq_measurable_comp
  refine ⟨κ, hκ, ?_⟩
  intro ω
  change K n ω = κ (X ω)
  exact congrFun hκeq ω

theorem step3_fixed_prefix_survival_bound {Ω : Type u} [MeasurableSpace Ω]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P)
    (n : ℕ) (κ : (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n))
    (hκ : Measurable κ) (v : Fin n → I)
    (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β₀ : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
        kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h135 : GateStatements.cor_key_estimates_survival.{u}) :
    P {ω | NotDiscardedUpTo (e ω) (s ω)
      (discardRuleOf (e ω) (v '' κ ((fun t => e ω t), (s ω, v))))
      (expNeg β₀) (U n ω) ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊} ≤
      ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
  let η : Ω → I → Set I := fun ω m =>
    discardRuleOf (e ω) (v '' κ ((fun t => e ω t), (s ω, v))) m
  have hη (ω : Ω) : IsDiscardingRule (e ω) (s ω) (η ω) := by
    exact LISPowerLaw.Proofs.BalancedCells.isDiscardingRule_discardRuleOf
      (e ω) (s ω) (v '' κ ((fun t => e ω t), (s ω, v)))
  have hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1} := by
    simpa [η] using measurableSet_mem_discardRuleOf_prefix_factor e s n κ hκ v
  have hUn : HasLaw (fun ω => U n ω) (volume : Measure I) P := by
    have hi := hU.aemeasurable.eval n
    refine ⟨hi, ?_⟩
    calc
      P.map (fun ω => U n ω) = (P.map (fun ω i => U i ω)).map (fun x => x n) := by
        simpa only [Function.comp_def] using
          ((measurable_pi_apply n).aemeasurable.map_map_of_aemeasurable
            hU.aemeasurable).symm
      _ = (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map (fun x => x n) := by
        rw [hU.map_eq]
      _ = volume := by
        simpa using (Measure.infinitePi_map_eval
          (μ := fun _ : ℕ => (volume : Measure I)) n)
  have hInd : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω => U n ω) P := hU_ind.comp measurable_id (measurable_pi_apply n)
  exact h135 p hp0 hp1 P e s (fun ω => U n ω) he_meas he hs hes hUn hInd
    η hη hη_meas β₀ δ hatt ε hε0 hε1

set_option linter.style.haveILetI false in
set_option linter.style.haveILetI false in
theorem measurableSet_step3_fixed_prefix_event
    (n k : ℕ) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (κ : (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n))
    (hκ : Measurable κ) (v : Fin n → I) :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I |
      NotDiscardedUpTo q.1.1 q.1.2
        (discardRuleOf q.1.1
          (v '' κ ((fun t => q.1.1 t), (q.1.2, v)))) r q.2 k} := by
  classical
  letI : Finite (Set (Fin n)) := Finite.of_injective
    (fun S : Set (Fin n) => fun i => decide (i ∈ S)) (by
      intro S T hST
      ext i
      have hmem := congrFun hST i
      simpa using hmem)
  haveI : Countable (Set (Fin n)) := inferInstance
  let F : (C(I, ℝ) × (ℕ → Sign)) × I →
      (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) :=
    fun q => ((fun t => q.1.1 t), (q.1.2, v))
  have hF : Measurable F := by
    have hraw : Measurable (fun q : (C(I, ℝ) × (ℕ → Sign)) × I =>
        fun t => q.1.1 t) := by
      apply measurable_pi_iff.2
      intro t
      exact continuous_eval.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_const)
    have hsign : Measurable (fun q : (C(I, ℝ) × (ℕ → Sign)) × I => q.1.2) :=
      measurable_snd.comp measurable_fst
    exact hraw.prodMk (hsign.prodMk measurable_const)
  let B (S : Set (Fin n)) : Set ((C(I, ℝ) × (ℕ → Sign)) × I) :=
    {q | κ (F q) = S}
  let D (S : Set (Fin n)) : Set ((C(I, ℝ) × (ℕ → Sign)) × I) :=
    {q | NotDiscardedUpTo q.1.1 q.1.2
      (discardRuleOf q.1.1 (v '' S)) r q.2 k}
  have hB (S : Set (Fin n)) : MeasurableSet (B S) :=
    (measurableSet_singleton S).preimage (hκ.comp hF)
  let Q : (C(I, ℝ) × (ℕ → Sign)) × I →
      C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I :=
    fun q => (q.1.1, q.1.2, v, q.2)
  have hQ : Measurable Q := by fun_prop
  have hD (S : Set (Fin n)) : MeasurableSet (D S) :=
    (LISPowerLaw.Proofs.CellMeasurability.measurableSet_notDiscardedUpTo_discardRuleOf
      r k n S).preimage hQ
  have hEq : {q : (C(I, ℝ) × (ℕ → Sign)) × I |
      NotDiscardedUpTo q.1.1 q.1.2
        (discardRuleOf q.1.1 (v '' κ (F q))) r q.2 k} =
      ⋃ S : Set (Fin n), B S ∩ D S := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, B, D]
    constructor
    · intro h
      exact ⟨κ (F q), rfl, h⟩
    · rintro ⟨S, hS, hND⟩
      rw [hS]
      exact hND
  rw [hEq]
  exact MeasurableSet.iUnion fun S => (hB S).inter (hD S)

set_option linter.style.haveILetI false in
theorem measurableSet_step3_joint_event
    (n k : ℕ) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (κ : (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) → Set (Fin n))
    (hκ : Measurable κ) :
    MeasurableSet {q : (Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I) |
      NotDiscardedUpTo q.2.1.1 q.2.1.2
        (discardRuleOf q.2.1.1
          (q.1 '' κ ((fun t => q.2.1.1 t), (q.2.1.2, q.1)))) r q.2.2 k} := by
  classical
  letI : Finite (Set (Fin n)) := Finite.of_injective
    (fun S : Set (Fin n) => fun i => decide (i ∈ S)) (by
      intro S T hST
      ext i
      have hmem := congrFun hST i
      simpa using hmem)
  haveI : Countable (Set (Fin n)) := inferInstance
  let F : (Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I) →
      (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) :=
    fun q => ((fun t => q.2.1.1 t), (q.2.1.2, q.1))
  have hF : Measurable F := by
    have hraw : Measurable (fun q : (Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I) =>
        fun t => q.2.1.1 t) := by
      apply measurable_pi_iff.2
      intro t
      exact continuous_eval.measurable.comp
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)
    have hsign : Measurable (fun q : (Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I) =>
        q.2.1.2) := measurable_snd.comp (measurable_fst.comp measurable_snd)
    exact hraw.prodMk (hsign.prodMk measurable_fst)
  let B (S : Set (Fin n)) : Set ((Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I)) :=
    {q | κ (F q) = S}
  let D (S : Set (Fin n)) : Set ((Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I)) :=
    {q | NotDiscardedUpTo q.2.1.1 q.2.1.2
      (discardRuleOf q.2.1.1 (q.1 '' S)) r q.2.2 k}
  have hB (S : Set (Fin n)) : MeasurableSet (B S) :=
    (measurableSet_singleton S).preimage (hκ.comp hF)
  let Q : (Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I) →
      C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I :=
    fun q => (q.2.1.1, q.2.1.2, q.1, q.2.2)
  have hQ : Measurable Q := by fun_prop
  have hD (S : Set (Fin n)) : MeasurableSet (D S) :=
    (LISPowerLaw.Proofs.CellMeasurability.measurableSet_notDiscardedUpTo_discardRuleOf
      r k n S).preimage hQ
  have hEq : {q : (Fin n → I) × ((C(I, ℝ) × (ℕ → Sign)) × I) |
      NotDiscardedUpTo q.2.1.1 q.2.1.2
        (discardRuleOf q.2.1.1
          (q.1 '' κ ((fun t => q.2.1.1 t), (q.2.1.2, q.1)))) r q.2.2 k} =
      ⋃ S : Set (Fin n), B S ∩ D S := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, B, D]
    constructor
    · intro h
      exact ⟨κ (F q), rfl, h⟩
    · rintro ⟨S, hS, hND⟩
      rw [hS]
      exact hND
  rw [hEq]
  exact MeasurableSet.iUnion fun S => (hB S).inter (hD S)

theorem measure_le_of_independent_sections {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → α) (B : Ω → β) (μV : Measure α) [IsProbabilityMeasure μV]
    (μB : Measure β) [IsProbabilityMeasure μB] (event : α → β → Prop) (c : ℝ≥0∞)
    (hV : HasLaw V μV P) (hB : HasLaw B μB P)
    (hVB : IndepFun V B P)
    (hEvent : MeasurableSet {q : α × β | event q.1 q.2})
    (hSection : ∀ v, μB {b | event v b} ≤ c) :
    P {ω | event (V ω) (B ω)} ≤ c := by
  have hPair : HasLaw (fun ω => (V ω, B ω)) (μV.prod μB) P :=
    hVB.hasLaw_prod hV hB
  calc
    P {ω | event (V ω) (B ω)} = μV.prod μB {q | event q.1 q.2} :=
      hPair.measure_eq hEvent
    _ = ∫⁻ v, μB {b | event v b} ∂μV := Measure.prod_apply hEvent
    _ ≤ ∫⁻ _v : α, c ∂μV := lintegral_mono hSection
    _ = c := by simp

set_option linter.style.haveILetI false in
theorem step3_conditional_key_estimate_of_gates (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P)
    (K : (n : ℕ) → Ω → Set (Fin n))
    (hK_meas : ∀ (n : ℕ) (S : Set (Fin n)), MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U i ω)) inferInstance]
      {ω | K n ω = S})
    (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β₀ : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
        kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
    (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h135 : GateStatements.cor_key_estimates_survival.{u}) :
    P {ω | NotDiscardedUpTo (e ω) (s ω)
      (discardRuleOf (e ω) ((fun i : Fin n => U i ω) '' K n ω))
      (expNeg β₀) (U n ω) ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊} ≤
      ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
  classical
  obtain ⟨κ, hκ, hK_eq⟩ := step3_conditional_key_estimate_factor_K e s U K hK_meas n
  let V : Ω → Fin n → I := fun ω i => U i ω
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let W : Ω → I := fun ω => U n ω
  let B : Ω → (C(I, ℝ) × (ℕ → Sign)) × I := fun ω => (X ω, W ω)
  let event : (Fin n → I) → ((C(I, ℝ) × (ℕ → Sign)) × I) → Prop := fun v b =>
    NotDiscardedUpTo b.1.1 b.1.2
      (discardRuleOf b.1.1 (v '' κ ((fun t => b.1.1 t), (b.1.2, v))))
      (expNeg β₀) b.2 ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
  have hXmeas : AEMeasurable X P := by
    exact (ContinuousMap.measurable_iff_eval.mpr he_meas).aemeasurable.prodMk
      hs.aemeasurable
  have hBmeas : AEMeasurable B P :=
    hXmeas.prodMk (hU.aemeasurable.eval n)
  let μB : Measure ((C(I, ℝ) × (ℕ → Sign)) × I) := P.map B
  haveI : IsProbabilityMeasure μB := inferInstance
  have hBlaw : HasLaw B μB P := hasLaw_map hBmeas
  have hVlaw := prefix_hasLaw P U hU n
  have hVmeas : AEMeasurable V P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    exact hU.aemeasurable.eval i
  have hWmeas : AEMeasurable W P := hU.aemeasurable.eval n
  let raw : Ω → I → ℝ := fun ω t => e ω t
  have hPathFactor : ∃ g : (I → ℝ) → C(I, ℝ), Measurable g ∧
      ∀ ω, e ω = g (raw ω) := by
    let mRaw : MeasurableSpace Ω := MeasurableSpace.comap raw inferInstance
    letI : MeasurableSpace Ω := mRaw
    have hPathComap : Measurable[mRaw] e := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (measurable_pi_apply t).comp (comap_measurable raw)
    obtain ⟨g, hg, hge⟩ := hPathComap.exists_eq_measurable_comp
    exact ⟨g, hg, fun ω => congrFun hge ω⟩
  obtain ⟨g, hg, hge⟩ := hPathFactor
  let liftRaw : (I → ℝ) × (ℕ → Sign) → C(I, ℝ) × (ℕ → Sign) :=
    fun z => (g z.1, z.2)
  have hliftRaw : Measurable liftRaw := (hg.comp measurable_fst).prodMk measurable_snd
  have hVU : Measurable ((fun z : ℕ → I => (fun i : Fin n => z i, z n))) := by
    fun_prop
  have hX_VW : IndepFun X (fun ω => (V ω, W ω)) P := by
    have h := hU_ind.comp hliftRaw hVU
    have hXeq (ω : Ω) : liftRaw ((fun t => e ω t), s ω) = X ω := by
      change (g (raw ω), s ω) = (e ω, s ω)
      exact congrArg (fun f : C(I, ℝ) => (f, s ω)) (hge ω).symm
    have hVWeq (ω : Ω) : (fun z : ℕ → I => (fun i : Fin n => z i, z n))
        (fun i => U i ω) = (V ω, W ω) := by
      ext <;> rfl
    exact h.congr (Filter.Eventually.of_forall hXeq)
      (Filter.Eventually.of_forall hVWeq)
  have hV_W : IndepFun V W P := prefix_indepFun_coordinate P U hU n
  have hV_B : IndepFun V B P := by
    have h := indepFun_left_prodMk_of_indepFun X V W hXmeas hVmeas hWmeas hX_VW hV_W
    simpa [B, X] using h
  have hTargetMeas := measurableSet_step3_joint_event n
    ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ (expNeg β₀) κ hκ
  have hSection (v : Fin n → I) :
      μB {b | event v b} ≤ ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
    have hFixed := step3_fixed_prefix_survival_bound p hp0 hp1 P e s U he_meas he hs hU
      hes hU_ind n κ hκ v β₀ δ hatt ε hε0 hε1 h135
    have hFixedMeas := measurableSet_step3_fixed_prefix_event
      n ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ (expNeg β₀) κ hκ v
    have hEq := hBlaw.measure_eq hFixedMeas
    have hP : P {ω | event v (B ω)} ≤
        ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
      simpa [event, B, X, W] using hFixed
    rw [← hEq]
    exact hP
  have hResult := measure_le_of_independent_sections P V B
    (Measure.pi fun _ : Fin n => (volume : Measure I)) μB event
    (ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩))
    hVlaw hBlaw hV_B hTargetMeas hSection
  have hEventEq : {ω | event (V ω) (B ω)} =
      {ω | NotDiscardedUpTo (e ω) (s ω)
        (discardRuleOf (e ω) (V ω '' K n ω))
        (expNeg β₀) (U n ω) ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊} := by
    ext ω
    simp only [event, V, B, X, W, Set.mem_ofPred_eq]
    rw [hK_eq ω]
  simpa [hEventEq] using hResult

end LISPowerLaw.Proofs.BalancedPoisson

end
