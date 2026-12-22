module

public import LISPowerLaw.Frozen.D114_permLISOn
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.LawTransfer.LISChoice
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity
public import LISPowerLaw.Proofs.FragmentCells.Core

/-! Conditional proof ingredients for the two-point function bound (T155). -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- For thresholds at least one, the desired probability estimate follows from the probability
bound alone whenever the exponent is nonnegative. -/
theorem probability_le_rpow_of_one_le
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (ε : Set.Ioi (0 : ℝ)) (hε : 1 ≤ (ε : ℝ))
    (β : ℝ) (hβ : 0 ≤ β) :
    P A ≤ ENNReal.ofReal ((ε : ℝ) ^ β) := by
  calc
    P A ≤ 1 := by
      calc
        P A ≤ P Set.univ := measure_mono (Set.subset_univ A)
        _ = 1 := measure_univ
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal ((ε : ℝ) ^ β) :=
      ENNReal.ofReal_le_ofReal (Real.one_le_rpow hε hβ)

/-- The large-threshold branch of T155: for `ε ≥ 1`, the probability bound is immediate. -/
theorem twoTag_estimate_large_epsilon
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (ε : Set.Ioi (0 : ℝ)) (hε : 1 ≤ (ε : ℝ)) :
    P {ω |
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω))} ≤
      ENNReal.ofReal (1 * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  have hLam : 0 < lambdaLower ⟨p, hp0, hp1⟩ :=
    (lambdaLower_spec ⟨p, hp0, hp1⟩).1.1
  simpa only [one_mul] using probability_le_rpow_of_one_le P {ω |
    ((taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)) ∧
    ((taggedHittingTime (e ω) (V ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V ω))} ε hε
      (2 * lambdaLower ⟨p, hp0, hp1⟩)
      (mul_nonneg (by norm_num) (le_of_lt hLam))

/-- On `(0, 1]`, the first-moment exponent dominates the two-point exponent in the
complement-of-splitting estimate. -/
theorem rpow_one_add_lambda_le_two_lambda
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ε : Set.Ioi (0 : ℝ)) (hε : (ε : ℝ) ≤ 1) :
    (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩) ≤
      (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩) := by
  have hLamUpper := (lambdaLower_spec ⟨p, hp0, hp1⟩).1.2
  exact Real.rpow_le_rpow_of_exponent_ge ε.2 hε (by linarith)

/-- Split the joint survival event at the separating-cell event. -/
theorem probability_split_by_event
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (A G : Set Ω) :
    P A ≤ P (A ∩ G) + P (A ∩ Gᶜ) := by
  calc
    P A ≤ P ((A ∩ G) ∪ (A ∩ Gᶜ)) := by
      apply measure_mono
      intro ω hω
      by_cases hG : ω ∈ G
      · exact Or.inl ⟨hω, hG⟩
      · exact Or.inr ⟨hω, hG⟩
    _ ≤ P (A ∩ G) + P (A ∩ Gᶜ) := measure_union_le _ _

/-- Tonelli's formula for the state and two uniform tags, written as iterated fiber measures. -/
theorem measure_prod_pair_lintegral
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set (X × (I × I))) (hA : MeasurableSet A) :
    μ.prod ((volume : Measure I).prod volume) A =
      ∫⁻ x, ∫⁻ u, volume {v | (x, (u, v)) ∈ A} ∂(volume : Measure I) ∂μ := by
  rw [Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  rw [Measure.prod_apply (measurable_prodMk_left hA)]
  apply lintegral_congr
  intro u
  rfl

/-- Integrating a survival condition on the first tag and a cell condition on the second tag
reduces the product probability to the cell-fiber volume. -/
theorem measure_survival_cell_prod_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set (X × I)) (D : Set (X × (I × I)))
    (hS : MeasurableSet S) (hD : MeasurableSet D) :
    μ.prod ((volume : Measure I).prod volume)
      {z | (z.1, z.2.1) ∈ S ∧ z ∈ D} =
    ∫⁻ x, ∫⁻ u, volume {v | (x, u) ∈ S ∧ (x, (u, v)) ∈ D}
      ∂(volume : Measure I) ∂μ := by
  classical
  let A : Set (X × (I × I)) := {z | (z.1, z.2.1) ∈ S ∧ z ∈ D}
  have hS' : MeasurableSet {z : X × (I × I) | (z.1, z.2.1) ∈ S} :=
    hS.preimage (by fun_prop)
  have hA : MeasurableSet A := hS'.inter (hD.preimage measurable_id)
  rw [measure_prod_pair_lintegral μ A hA]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro u
  rfl

/-- Measurability of the volume of the `V`-fiber in a survival-cell event. -/
theorem measurable_survival_cell_fiber_volume
    {X : Type*} [MeasurableSpace X]
    (S : Set (X × I)) (D : Set (X × (I × I)))
    (hS : MeasurableSet S) (hD : MeasurableSet D) :
    Measurable fun z : X × I =>
      volume {v | (z.1, z.2) ∈ S ∧ (z.1, (z.2, v)) ∈ D} := by
  let A : Set (I × (X × I)) :=
    {z | (z.2.1, z.2.2) ∈ S ∧ (z.2.1, (z.2.2, z.1)) ∈ D}
  have hmapS : Measurable fun z : I × (X × I) => (z.2.1, z.2.2) :=
    measurable_snd.fst.prodMk measurable_snd.snd
  have hmapD : Measurable fun z : I × (X × I) => (z.2.1, (z.2.2, z.1)) :=
    measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)
  have hA : MeasurableSet A :=
    (hS.preimage hmapS).inter (hD.preimage hmapD)
  have hkernel := ProbabilityTheory.Kernel.measurable_kernel_prodMk_right
    (κ := ProbabilityTheory.Kernel.const (X × I) (volume : Measure I)) hA
  have hfiber (z : X × I) :
      {v | (z.1, z.2) ∈ S ∧ (z.1, (z.2, v)) ∈ D} =
        (fun v => (v, z)) ⁻¹' A := by
    ext v
    simp [A]
  simpa only [ProbabilityTheory.Kernel.const_apply, hfiber] using hkernel

/-- Transfer the preceding product integral to random variables with the corresponding joint law. -/
theorem measure_survival_cell_event_eq_of_hasLaw
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (μ : Measure X) (x : Ω → X) (U V : Ω → I)
    (hJoint : HasLaw (fun ω => (x ω, (U ω, V ω)))
      (μ.prod ((volume : Measure I).prod volume)) P)
    (S : Set (X × I)) (D : Set (X × (I × I)))
    (hS : MeasurableSet S) (hD : MeasurableSet D) :
    P {ω | (x ω, U ω) ∈ S ∧ (x ω, (U ω, V ω)) ∈ D} =
      ∫⁻ y, ∫⁻ u, volume {v | (y, u) ∈ S ∧ (y, (u, v)) ∈ D}
        ∂(volume : Measure I) ∂μ := by
  let A : Set (X × (I × I)) := {z | (z.1, z.2.1) ∈ S ∧ z ∈ D}
  have hS' : MeasurableSet {z : X × (I × I) | (z.1, z.2.1) ∈ S} :=
    hS.preimage (by fun_prop)
  have hA : MeasurableSet A := hS'.inter (hD.preimage measurable_id)
  calc
    P {ω | (x ω, U ω) ∈ S ∧ (x ω, (U ω, V ω)) ∈ D} =
        μ.prod ((volume : Measure I).prod volume) A := by
      simpa only [A] using hJoint.measure_eq hA
    _ = ∫⁻ y, ∫⁻ u, volume {v | (y, u) ∈ S ∧ (y, (u, v)) ∈ D}
        ∂(volume : Measure I) ∂μ := measure_survival_cell_prod_eq μ S D hS hD

/-- T156 and T163 give measurable trace sets for the survival and hitting-cell predicates. -/
theorem survival_cell_trace_sets
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ)) :
    ∃ S : Set (((I → ℝ) × (ℕ → Sign)) × I), MeasurableSet S ∧
      (∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t : I),
        (((f : I → ℝ), w), t) ∈ S ↔
          ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t)) ∧
    ∃ D : Set (((I → ℝ) × (ℕ → Sign)) × (I × I)), MeasurableSet D ∧
      (∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t v : I),
        (((f : I → ℝ), w), (t, v)) ∈ D ↔
          v ∈ taggedCell f t (taggedHittingTime f t ε)) := by
  obtain ⟨SA, hSA, hSTrace⟩ := h156 ε
  obtain ⟨DA, hDA, hDTrace⟩ := h163 ε
  let S : Set (((I → ℝ) × (ℕ → Sign)) × I) :=
    {z | (z.1.1, (z.1.2, z.2)) ∈ SA}
  have hS : MeasurableSet S := hSA.preimage (by fun_prop)
  let D : Set (((I → ℝ) × (ℕ → Sign)) × (I × I)) :=
    {z | (z.1.1, (z.2.1, z.2.2)) ∈ DA}
  have hD : MeasurableSet D := hDA.preimage (by fun_prop)
  refine ⟨S, hS, ?_, D, hD, ?_⟩
  · intro f w t
    exact hSTrace f w t
  · intro f w t v
    exact hDTrace f t v
/-- Projecting the joint independence of the two tags from the excursion and sign sequence
gives the independence needed to apply a one-tag estimate to either tag. -/
theorem twoTag_indep_state
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → I} {state : Ω → (I → ℝ) × (ℕ → Sign)}
    (hUV : IndepFun (fun ω => (U ω, V ω)) state P) :
    IndepFun U state P ∧ IndepFun V state P := by
  constructor
  · exact hUV.comp measurable_fst measurable_id
  · exact hUV.comp measurable_snd measurable_id

/-- An independent uniform tag avoids the nonregular points of almost every excursion. -/
theorem ae_independent_uniform_regular_tag
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun (fun ω => (e ω, s ω)) U P) :
    ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let A : C(I, ℝ) × (ℕ → Sign) → I → Prop := fun x t => IsRegularPoint x.1 t
  have hX : AEMeasurable X P :=
    (Regularity.measurable_continuous_sample he_meas).aemeasurable.prodMk hs_meas
  have hXlaw : HasLaw X (P.map X) P := hasLaw_map hX
  have hR1 := Regularity.ae_volume_not_isRegularPoint he_meas he
  have hR1state : ∀ᵐ x ∂(P.map X),
      volume {t : I | ¬ IsRegularPoint x.1 t} = 0 := by
    have hstateSet : MeasurableSet {x : C(I, ℝ) × (ℕ → Sign) |
        volume {t : I | ¬ IsRegularPoint x.1 t} = 0} :=
      (Regularity.measurableSet_volume_not_isRegularPoint).preimage measurable_fst
    rw [← hXlaw.ae_iff (measurableSet_setOfPred.1 hstateSet)]
    exact hR1
  have hprod : ∀ᵐ x ∂(P.map X), ∀ᵐ t ∂(P.map U), A x t := by
    filter_upwards [hR1state] with x hx
    have hregular : ∀ᵐ t : I ∂(volume : Measure I), IsRegularPoint x.1 t := by
      rw [ae_iff]
      exact hx
    simpa only [hU.map_eq] using hregular
  have hA : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I | A q.1 q.2} := by
    change MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I |
      IsRegularPoint q.1.1 q.2}
    exact Regularity.measurableSet_isRegularPoint_joint.preimage
      (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × I => (q.1.1, q.2) by fun_prop)
  have hregular := Lemma22.ae_pair_of_indep_of_ae_product
    X U hX hU.aemeasurable hUind A hA hprod
  simpa only [X, A] using hregular

/-- Both coordinates in a two-tag setting are regular points almost surely. -/
theorem ae_twoTag_regular_points
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P) :
    ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) ∧ IsRegularPoint (e ω) (V ω) := by
  let rawState : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t => e ω t), s ω)
  let state : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let Useq : ℕ → Ω → I := fun _ ω => U ω
  let Vseq : ℕ → Ω → I := fun _ ω => V ω
  have hRaw : IndepFun rawState (fun ω => (U ω, V ω)) P := hUVind.symm
  have hRawU : IndepFun rawState U P := hRaw.comp measurable_id measurable_fst
  have hRawV : IndepFun rawState V P := hRaw.comp measurable_id measurable_snd
  have hconst : Measurable fun t : I => fun _ : ℕ => t :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have hRawUseq : IndepFun rawState (fun ω i => Useq i ω) P := by
    change IndepFun rawState (fun ω _ => U ω) P
    exact hRawU.comp measurable_id hconst
  have hRawVseq : IndepFun rawState (fun ω i => Vseq i ω) P := by
    change IndepFun rawState (fun ω _ => V ω) P
    exact hRawV.comp measurable_id hconst
  have hStateUseq : IndepFun state (fun ω i => Useq i ω) P :=
    LawTransfer.indepFun_continuousState_of_raw e s Useq hRawUseq
  have hStateVseq : IndepFun state (fun ω i => Vseq i ω) P :=
    LawTransfer.indepFun_continuousState_of_raw e s Vseq hRawVseq
  have hStateU : IndepFun state U P := by
    change IndepFun state (fun ω => U ω) P
    exact hStateUseq.comp measurable_id (measurable_pi_apply 0)
  have hStateV : IndepFun state V P := by
    change IndepFun state (fun ω => V ω) P
    exact hStateVseq.comp measurable_id (measurable_pi_apply 0)
  filter_upwards
    [ae_independent_uniform_regular_tag e s U he_meas hs_meas he hU hStateU,
      ae_independent_uniform_regular_tag e s V he_meas hs_meas he hV hStateV]
    with ω hUreg hVreg
  exact ⟨hUreg, hVreg⟩

/-- A uniform tag lies in the open unit interval almost surely. -/
theorem ae_uniform_tag_interior
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Ω → I) (hT : HasLaw T (volume : Measure I) P) :
    ∀ᵐ ω ∂P, T ω ∈ Set.Ioo (0 : I) 1 := by
  have hbad : volume {t : I | ¬ t ∈ Set.Ioo (0 : I) 1} = 0 := by
    have hsub : {t : I | ¬ t ∈ Set.Ioo (0 : I) 1} ⊆ ({0, 1} : Set I) := by
      intro t ht
      simp only [Set.mem_Ioo, not_and_or] at ht
      rcases ht with ht0 | ht1
      · have htEq : t = 0 := le_antisymm (le_of_not_gt ht0) t.property.1
        simp [htEq]
      · have htEq : t = 1 := le_antisymm t.property.2 (le_of_not_gt ht1)
        simp [htEq]
    have hpair : volume ({0, 1} : Set I) = 0 := by
      apply le_antisymm
      · calc
          volume ({0, 1} : Set I) = volume (({0} : Set I) ∪ {1}) := by congr 1
          _ ≤ volume ({0} : Set I) + volume ({1} : Set I) := measure_union_le _ _
          _ = 0 := by simp
      · exact bot_le
    exact measure_mono_null hsub hpair
  exact (hT.ae_iff (measurableSet_setOfPred.1 measurableSet_Ioo)).2 (ae_iff.mpr hbad)

/-- The sampled tags are positive points of their excursions and therefore belong to their
own tagged hitting cells, almost surely. -/
theorem ae_twoTag_self_cell
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂P,
      U ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ∧
      V ω ∈ taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε) := by
  have hregular := ae_twoTag_regular_points e s U V he_meas
    hs_meas he hU hV hUVind
  have hpositive := ExcursionRegularity.ae_pos_interior e he_meas he
  have hUinterior := ae_uniform_tag_interior U hU
  have hVinterior := ae_uniform_tag_interior V hV
  filter_upwards [hregular, hpositive, hUinterior, hVinterior]
    with ω hreg hpos hUint hVint
  have hUpos : 0 < e ω (U ω) := hpos (U ω)
    (by exact_mod_cast hUint.1) (by exact_mod_cast hUint.2)
  have hVpos : 0 < e ω (V ω) := hpos (V ω)
    (by exact_mod_cast hVint.1) (by exact_mod_cast hVint.2)
  exact ⟨(FragmentCells.taggedHittingTime_lt_of_isRegularPoint hreg.1 hUpos ε).2,
    (FragmentCells.taggedHittingTime_lt_of_isRegularPoint hreg.2 hVpos ε).2⟩

/-- When the two tagged cells agree, joint survival reduces to survival at `U` together with
membership of the independent tag `V` in `U`'s cell, up to the null set where `V` is not in its
own cell. -/
theorem ae_twoTag_equal_cells_reduce_to_U_cell
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P) (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂P,
      (((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω)) ∧
        taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
          taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)) →
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) := by
  filter_upwards [ae_twoTag_self_cell e s U V he_meas hs_meas he hU hV hUVind ε]
    with ω hself
  rintro ⟨hU, _hV, hcells⟩
  exact ⟨hU, hcells ▸ hself.2⟩

/-- The extended-real mass of a tagged cell is the `ofReal` image of its real fragment length. -/
theorem ofReal_taggedFragmentLength_eq_volume
    (f : C(I, ℝ)) (t : I) (h : ℝ) :
    ENNReal.ofReal (taggedFragmentLength f t h) =
      (volume : Measure I) (taggedCell f t h) := by
  rw [taggedFragmentLength, ENNReal.ofReal_toReal]
  exact measure_ne_top _ _

/-- For a continuous excursion path, the two measurable traces have the expected cell-volume
fiber, and that volume is the fragment length used by T154. -/
theorem survival_cell_fiber_eq_ofReal_length
    (ε : Set.Ioi (0 : ℝ))
    (S : Set (((I → ℝ) × (ℕ → Sign)) × I))
    (D : Set (((I → ℝ) × (ℕ → Sign)) × (I × I)))
    (hSTrace : ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t : I),
      (((f : I → ℝ), w), t) ∈ S ↔
        ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t))
    (hDTrace : ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t v : I),
      (((f : I → ℝ), w), (t, v)) ∈ D ↔
        v ∈ taggedCell f t (taggedHittingTime f t ε))
    (f : C(I, ℝ)) (w : ℕ → Sign) (t : I) :
    volume {v | (((f : I → ℝ), w), t) ∈ S ∧
      (((f : I → ℝ), w), (t, v)) ∈ D} =
      ENNReal.ofReal (if ((taggedHittingTime f t ε : EReal) <
          taggedKillingHeight f w t) then
        taggedFragmentLength f t (taggedHittingTime f t ε) else 0) := by
  by_cases hsurvive : ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t)
  · have hfiber : {v | (((f : I → ℝ), w), t) ∈ S ∧
        (((f : I → ℝ), w), (t, v)) ∈ D} =
      taggedCell f t (taggedHittingTime f t ε) := by
      ext v
      simp only [Set.mem_ofPred_eq]
      rw [hSTrace, hDTrace]
      simp [hsurvive]
    simp [hfiber, hsurvive, ofReal_taggedFragmentLength_eq_volume]
  · have hfiber : {v | (((f : I → ℝ), w), t) ∈ S ∧
        (((f : I → ℝ), w), (t, v)) ∈ D} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hsurvive ((hSTrace f w t).mp hv.1)
    simp [hfiber, hsurvive]

/-- The `V ∈ U`-cell event has the T154 first-moment integrand after integrating out `V`. -/
theorem survival_U_cell_event_eq_length_integral
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
      ∫⁻ y, ∫⁻ u, ENNReal.ofReal (if
        ((taggedHittingTime y.1 u ε : EReal) < taggedKillingHeight y.1 y.2 u) then
          taggedFragmentLength y.1 u (taggedHittingTime y.1 u ε) else 0)
        ∂(volume : Measure I) ∂(P.map fun ω => (e ω, s ω)) := by
  obtain ⟨S, hS, hSTrace, D, hD, hDTrace⟩ :=
    survival_cell_trace_sets h156 h163 ε
  let state : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let S' : Set ((C(I, ℝ) × (ℕ → Sign)) × I) :=
    {z | (((z.1.1 : I → ℝ), z.1.2), z.2) ∈ S}
  let D' : Set ((C(I, ℝ) × (ℕ → Sign)) × (I × I)) :=
    {z | (((z.1.1 : I → ℝ), z.1.2), z.2) ∈ D}
  have hcoe : Measurable fun f : C(I, ℝ) => (f : I → ℝ) := by
    apply measurable_pi_iff.mpr
    intro t
    exact (continuous_eval_const t).measurable
  have hSmap : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I =>
      (((z.1.1 : I → ℝ), z.1.2), z.2) :=
    ((hcoe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hDmap : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × (I × I) =>
      (((z.1.1 : I → ℝ), z.1.2), z.2) :=
    ((hcoe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hS' : MeasurableSet S' := hS.preimage hSmap
  have hD' : MeasurableSet D' := hD.preimage hDmap
  have hSTrace' : ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t : I),
      ((f, w), t) ∈ S' ↔
        ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t) := by
    intro f w t
    exact hSTrace f w t
  have hDTrace' : ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t v : I),
      ((f, w), (t, v)) ∈ D' ↔
        v ∈ taggedCell f t (taggedHittingTime f t ε) := by
    intro f w t v
    exact hDTrace f w t v
  let rawState : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t => e ω t), s ω)
  let tagSeq : ℕ → Ω → I := fun i ω => if i % 2 = 0 then U ω else V ω
  have hencode : Measurable fun z : I × I => fun i : ℕ => if i % 2 = 0 then z.1 else z.2 := by
    apply measurable_pi_iff.mpr
    intro i
    split_ifs <;> fun_prop
  have hrawSeq : IndepFun rawState (fun ω i => tagSeq i ω) P := by
    change IndepFun rawState (fun ω i => if i % 2 = 0 then U ω else V ω) P
    exact hUVind.symm.comp measurable_id (hencode.comp (measurable_fst.prodMk measurable_snd))
  have hstateSeq : IndepFun state (fun ω i => tagSeq i ω) P :=
    LawTransfer.indepFun_continuousState_of_raw e s tagSeq hrawSeq
  have hstatePair : IndepFun state (fun ω => (U ω, V ω)) P := by
    have h := hstateSeq.comp measurable_id
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    have hseq : (fun ω => (tagSeq 0 ω, tagSeq 1 ω)) =
        (fun ω => (U ω, V ω)) := by
      funext ω
      simp [tagSeq]
    rw [← hseq]
    exact h
  have hstate : AEMeasurable state P :=
    (Regularity.measurable_continuous_sample he_meas).aemeasurable.prodMk hs_meas
  have hpair : HasLaw (fun ω => (U ω, V ω)) ((volume : Measure I).prod volume) P :=
    hUV.hasLaw_prod hU hV
  have hJoint : HasLaw (fun ω => (state ω, (U ω, V ω)))
      ((P.map state).prod ((volume : Measure I).prod volume)) P := by
    simpa only [state] using hstatePair.hasLaw_prod (hasLaw_map hstate) hpair
  have hEvent : P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
      P {ω | (state ω, U ω) ∈ S' ∧ (state ω, (U ω, V ω)) ∈ D'} := by
    congr 1
    ext ω
    exact (hSTrace' (e ω) (s ω) (U ω)).symm.and
      (hDTrace' (e ω) (s ω) (U ω) (V ω)).symm
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
        P {ω | (state ω, U ω) ∈ S' ∧ (state ω, (U ω, V ω)) ∈ D'} := hEvent
    _ = ∫⁻ y, ∫⁻ u, volume {v | (y, u) ∈ S' ∧ (y, (u, v)) ∈ D'}
        ∂(volume : Measure I) ∂(P.map state) :=
      measure_survival_cell_event_eq_of_hasLaw P (P.map state) state U V hJoint
        S' D' hS' hD'
    _ = ∫⁻ y, ∫⁻ u, ENNReal.ofReal (if
        ((taggedHittingTime y.1 u ε : EReal) < taggedKillingHeight y.1 y.2 u) then
          taggedFragmentLength y.1 u (taggedHittingTime y.1 u ε) else 0)
        ∂(volume : Measure I) ∂(P.map state) := by
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro u
      change volume {v | (((y.1 : I → ℝ), y.2), u) ∈ S ∧
          (((y.1 : I → ℝ), y.2), (u, v)) ∈ D}
        = _
      exact survival_cell_fiber_eq_ofReal_length ε S D hSTrace hDTrace y.1 y.2 u
    _ = ∫⁻ y, ∫⁻ u, ENNReal.ofReal (if
        ((taggedHittingTime y.1 u ε : EReal) < taggedKillingHeight y.1 y.2 u) then
          taggedFragmentLength y.1 u (taggedHittingTime y.1 u ε) else 0)
        ∂(volume : Measure I) ∂(P.map fun ω => (e ω, s ω)) := by
      rfl
/-- The corresponding product law with the excursion represented in its continuous-path carrier. -/
theorem twoTag_continuous_state_pair_hasLaw_prod
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P) :
    HasLaw (fun ω => ((e ω, s ω), (U ω, V ω)))
      ((P.map fun ω => (e ω, s ω)).prod ((volume : Measure I).prod volume)) P := by
  let rawState : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t => e ω t), s ω)
  let state : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let tagSeq : ℕ → Ω → I := fun i ω => if i % 2 = 0 then U ω else V ω
  have hencode : Measurable fun z : I × I => fun i : ℕ => if i % 2 = 0 then z.1 else z.2 := by
    apply measurable_pi_iff.mpr
    intro i
    split_ifs <;> fun_prop
  have hrawSeq : IndepFun rawState (fun ω i => tagSeq i ω) P := by
    change IndepFun rawState (fun ω i => if i % 2 = 0 then U ω else V ω) P
    exact hUVind.symm.comp measurable_id (hencode.comp (measurable_fst.prodMk measurable_snd))
  have hstateSeq : IndepFun state (fun ω i => tagSeq i ω) P :=
    LawTransfer.indepFun_continuousState_of_raw e s tagSeq hrawSeq
  have hstatePair : IndepFun state (fun ω => (U ω, V ω)) P := by
    exact hstateSeq.comp measurable_id
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hstate : AEMeasurable state P :=
    (Regularity.measurable_continuous_sample he_meas).aemeasurable.prodMk hs_meas
  have hpair : HasLaw (fun ω => (U ω, V ω)) ((volume : Measure I).prod volume) P :=
    hUV.hasLaw_prod hU hV
  simpa only [state] using hstatePair.hasLaw_prod (hasLaw_map hstate) hpair

/-- Integrating out an independent uniform tag identifies the same-cell event with the
first-moment integral from T154. -/
theorem survival_U_cell_event_eq_first_moment_lintegral
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
      ∫⁻ ω, ENNReal.ofReal (if
        ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) then
          taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P := by
  obtain ⟨S, hS, hSTrace, D, hD, hDTrace⟩ :=
    survival_cell_trace_sets h156 h163 ε
  let state : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let S' : Set ((C(I, ℝ) × (ℕ → Sign)) × I) :=
    {z | (((z.1.1 : I → ℝ), z.1.2), z.2) ∈ S}
  let D' : Set ((C(I, ℝ) × (ℕ → Sign)) × (I × I)) :=
    {z | (((z.1.1 : I → ℝ), z.1.2), z.2) ∈ D}
  let q : ((C(I, ℝ) × (ℕ → Sign)) × I) → ℝ≥0∞ := fun z =>
    volume {v | (z.1, z.2) ∈ S' ∧ (z.1, (z.2, v)) ∈ D'}
  have hcoe : Measurable fun f : C(I, ℝ) => (f : I → ℝ) := by
    apply measurable_pi_iff.mpr
    intro t
    exact (continuous_eval_const t).measurable
  have hSmap : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I =>
      (((z.1.1 : I → ℝ), z.1.2), z.2) :=
    ((hcoe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hDmap : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × (I × I) =>
      (((z.1.1 : I → ℝ), z.1.2), z.2) :=
    ((hcoe.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hS' : MeasurableSet S' := hS.preimage hSmap
  have hD' : MeasurableSet D' := hD.preimage hDmap
  have hq : Measurable q := measurable_survival_cell_fiber_volume S' D' hS' hD'
  have hRawU : IndepFun (fun ω => ((fun t => e ω t), s ω)) U P :=
    hUVind.symm.comp measurable_id measurable_fst
  let Useq : ℕ → Ω → I := fun _ ω => U ω
  have hconst : Measurable fun t : I => fun _ : ℕ => t :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have hRawUseq : IndepFun (fun ω => ((fun t => e ω t), s ω))
      (fun ω i => Useq i ω) P := by
    change IndepFun (fun ω => ((fun t => e ω t), s ω)) (fun ω _ => U ω) P
    exact hRawU.comp measurable_id hconst
  have hStateUseq : IndepFun state (fun ω i => Useq i ω) P :=
    LawTransfer.indepFun_continuousState_of_raw e s Useq hRawUseq
  have hStateU : IndepFun state U P := by
    change IndepFun state (fun ω => U ω) P
    exact hStateUseq.comp measurable_id (measurable_pi_apply 0)
  have hstate : AEMeasurable state P :=
    (Regularity.measurable_continuous_sample he_meas).aemeasurable.prodMk hs_meas
  have hSU : HasLaw (fun ω => (state ω, U ω)) ((P.map state).prod volume) P :=
    hStateU.hasLaw_prod (hasLaw_map hstate) hU
  have hEvent := survival_U_cell_event_eq_length_integral P e s U V
    he_meas hs_meas hU hV hUV hUVind h156 h163 ε
  have hFiber (ω : Ω) : q (state ω, U ω) = ENNReal.ofReal
      (if ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) := by
    change volume {v | (((e ω : I → ℝ), s ω), U ω) ∈ S ∧
        (((e ω : I → ℝ), s ω), (U ω, v)) ∈ D} = _
    exact survival_cell_fiber_eq_ofReal_length ε S D hSTrace hDTrace (e ω) (s ω) (U ω)
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
        ∫⁻ y, ∫⁻ u, ENNReal.ofReal (if
          ((taggedHittingTime y.1 u ε : EReal) < taggedKillingHeight y.1 y.2 u) then
          taggedFragmentLength y.1 u (taggedHittingTime y.1 u ε) else 0)
          ∂(volume : Measure I) ∂(P.map state) := hEvent
    _ = ∫⁻ z, q z ∂((P.map state).prod volume) := by
      rw [MeasureTheory.lintegral_prod q hq.aemeasurable]
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro u
      change _ = volume {v | (((y.1 : I → ℝ), y.2), u) ∈ S ∧
          (((y.1 : I → ℝ), y.2), (u, v)) ∈ D}
      exact (survival_cell_fiber_eq_ofReal_length ε S D hSTrace hDTrace y.1 y.2 u).symm
    _ = ∫⁻ ω, q (state ω, U ω) ∂P := by
      rw [← hSU.map_eq]
      exact lintegral_map' hq.aemeasurable hSU.aemeasurable
    _ = ∫⁻ ω, ENNReal.ofReal (if
        ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) then
          taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P := by
      apply lintegral_congr
      intro ω
      exact hFiber ω

/-- The same-cell event probability is the T154 Bochner first moment. -/
theorem survival_U_cell_event_eq_first_moment
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ))
    (hInt : Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
      ENNReal.ofReal (∫ ω, (if
        ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) then
          taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) := by
  let m : Ω → ℝ := fun ω => if
    ((taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)) then
      taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0
  have hmInt : Integrable m P := by simpa only [m] using hInt
  have hmNonneg : 0 ≤ᵐ[P] m := Filter.Eventually.of_forall fun ω => by
    by_cases hsurvive : ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω))
    · simp [m, hsurvive]
      rw [taggedFragmentLength]
      exact ENNReal.toReal_nonneg
    · simp [m, hsurvive]
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
        ∫⁻ ω, ENNReal.ofReal (m ω) ∂P := by
      exact survival_U_cell_event_eq_first_moment_lintegral P e s U V
        he_meas hs_meas hU hV hUV hUVind h156 h163 ε
    _ = ENNReal.ofReal (∫ ω, m ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hmInt hmNonneg).symm

/-- T154's first-moment upper bound controls the same-cell part of the two-tag event. -/
theorem twoTag_same_cell_bound_of_first_moment
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ))
    (hInt : Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P)
    (hMoment : (∫ ω, (if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
      (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} ≤
      ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) := by
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} =
        ENNReal.ofReal (∫ ω, (if
          ((taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω)) then
            taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) :=
      survival_U_cell_event_eq_first_moment P e s U V he_meas hs_meas
        hU hV hUV hUVind h156 h163 ε hInt
    _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :=
      ENNReal.ofReal_le_ofReal hMoment

/-- On the complement of the separating-cell event, the joint survival probability is bounded
by the T154 first moment. -/
theorem twoTag_equal_cell_survival_bound
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P) (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ))
    (hInt : Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P)
    (hMoment : (∫ ω, (if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
      (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω)) ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} ≤
      ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) := by
  have hAE := ae_twoTag_equal_cells_reduce_to_U_cell e s U V he_meas hs_meas he
    hU hV hUVind ε
  have hsubset : {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω)) ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} ≤ᵐ[P]
      {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} := by
    filter_upwards [hAE] with ω hω
    intro hω'
    exact hω hω'
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω)) ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} ≤
      P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        V ω ∈ taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε)} :=
      measure_mono_ae hsubset
    _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :=
      twoTag_same_cell_bound_of_first_moment P p hp0 hp1 e s U V he_meas hs_meas
        hU hV hUV hUVind h156 h163 ε hInt hMoment

/-- For `ε ≤ 1`, the equal-cell contribution has the required two-point exponent. -/
theorem twoTag_equal_cell_branch_small_epsilon
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P) (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ)) (hε : (ε : ℝ) ≤ 1)
    (hInt : Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P)
    (hMoment : (∫ ω, (if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
      (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω)) ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} ≤
      ENNReal.ofReal ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω)) ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} ≤
      ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :=
      twoTag_equal_cell_survival_bound P p hp0 hp1 e s U V he_meas hs_meas he
        hU hV hUV hUVind h156 h163 ε hInt hMoment
    _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) :=
      ENNReal.ofReal_le_ofReal
        (rpow_one_add_lambda_le_two_lambda p hp0 hp1 ε hε)
end LISPowerLaw.Proofs.TwoTagBranching

end
