module

public import LISPowerLaw.Proofs.Paper.Asymptotics.SplitPast
public import LISPowerLaw.Frozen.T128_excursion_strong_branching

/-!
Apply the T155JointLaw rectangle argument on the smaller event where both
tags are retained through separation. Only the length marginal is restricted.
The private product-sampling maps are reproduced here to project T128's tags.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching
open scoped unitInterval ENNReal NNReal

noncomputable section

universe u

private abbrev J := ↥(Finset.univ : Finset (Fin 2))
private abbrev Sample := (Fin 2 → ExcursionState) × (J → ℝ)

private def idx (i : Fin 2) : J := ⟨i, Finset.mem_univ _⟩

private def draw (z : Sample) : ChildState × ChildState :=
  (projectChild (z.1 0, z.2 (idx 0)), projectChild (z.1 1, z.2 (idx 1)))

private theorem draw_meas : Measurable draw :=
  (measurable_projectChild.comp (by fun_prop : Measurable
    (fun z : Sample => (z.1 0, z.2 (idx 0))))).prodMk
  (measurable_projectChild.comp (by fun_prop : Measurable
    (fun z : Sample => (z.1 1, z.2 (idx 1)))))

private def sampleLaw (μ : Measure ExcursionState) : Measure Sample :=
  (Measure.pi fun _ : Fin 2 => μ).prod
    (Measure.pi fun _ : J => (volume : Measure ℝ).restrict I)

private theorem draw_law (μ : Measure ExcursionState) [IsProbabilityMeasure μ] :
    (sampleLaw μ).map draw = (μ.prod volume).prod (μ.prod volume) := by
  let ρ := (volume : Measure ℝ).restrict I
  have hρ : IsProbabilityMeasure ρ := ⟨by simp [ρ, Real.volume_Icc]⟩
  have hproj : Measure.map projectChild (μ.prod ρ) = μ.prod volume := by
    have hp : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
      continuous_projIcc.measurable
    have heq : Measure.map (Set.projIcc (0 : ℝ) 1 zero_le_one) ρ = volume := by
      rw [show ρ = _ from unitInterval.measurePreserving_subtypeVal.map_eq.symm,
        Measure.map_map hp measurable_subtypeVal]
      exact (show (Set.projIcc (0 : ℝ) 1 zero_le_one ∘ (Subtype.val : I → ℝ)) = id from
        funext (Set.projIcc_val _)) ▸ Measure.map_id
    change Measure.map (Prod.map id (Set.projIcc (0 : ℝ) 1 zero_le_one)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id hp, Measure.map_id, heq]
  let e : J ≃ Fin 2 := ⟨Subtype.val, idx, fun _ => rfl, fun _ => rfl⟩
  let r := fun v : J → ℝ => fun i => v (idx i)
  have hr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hre : r = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e) := by
    funext v i
    change v (idx i) = MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e v (e (idx i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have hm : Measure.map r (Measure.pi fun _ : J => ρ) = Measure.pi fun _ : Fin 2 => ρ := by
    rw [hre]
    exact Measure.pi_map_piCongrLeft e (fun _ : Fin 2 => ρ)
  let g := fun z : (Fin 2 → ExcursionState) × (Fin 2 → ℝ) =>
    (projectChild (z.1 0, z.2 0), projectChild (z.1 1, z.2 1))
  have hg : Measurable g := (measurable_projectChild.comp
    (((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))).prodMk
    (measurable_projectChild.comp (((measurable_pi_apply 1).comp measurable_fst).prodMk
      ((measurable_pi_apply 1).comp measurable_snd)))
  have H := t155_two_coordinate_child_law_eq_prod μ ρ projectChild measurable_projectChild
  rw [hproj] at H
  change Measure.map (g ∘ Prod.map id r)
    ((Measure.pi fun _ : Fin 2 => μ).prod (Measure.pi fun _ : J => ρ)) = _
  rw [← Measure.map_map hg (measurable_id.prodMap hr),
    ← Measure.map_prod_map _ _ measurable_id hr, Measure.map_id, hm]
  exact H

/-- Law of the stopped lengths and the two normalized children on live splits. -/
theorem live_joint_law
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (hsm : Measurable s)
    (hUm : Measurable U) (hVm : Measurable V) :
    ∃ Y : Ω → ChildState × ChildState, Measurable Y ∧
      Y =ᵐ[P] (fun ω => childPair (e ω) (s ω) (U ω) (V ω)) ∧
      let μ := P.map fun ω => fullState (e ω) (s ω)
      let X := fun ω => splitLengths (e ω) (U ω) (V ω)
      let R := P.restrict {ω | liveSplit (e ω) (s ω) (U ω) (V ω)}
      R.map (fun ω => (X ω, Y ω)) =
        (R.map X).prod ((μ.prod volume).prod (μ.prod volume)) := by
  let μ := P.map fun ω => fullState (e ω) (s ω)
  let X := fun ω => splitLengths (e ω) (U ω) (V ω)
  let A := {ω | liveSplit (e ω) (s ω) (U ω) (V ω)}
  let τ := fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)
  let T := t155PairTags U V
  have hem := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_t155_randomFullCellState P e s hem
      hs.aemeasurable)).2 inferInstance
  have hX : Measurable X := measurable_t155_twoTagStoppedCellLengths e U V hem hUm hVm
  have hA : MeasurableSet A := measurable_liveSplit e s U V hem hsm hUm hVm
  have hτ (h : ℝ) (hh : 0 ≤ h) :
      MeasurableSet[branchingPast e s T ⟨h, hh⟩] {ω | τ ω ≤ h} :=
    measurableSet_twoTagStoppedBarrier_le e s U V ⟨h, hh⟩
  have hAτ (h : ℝ) (hh : 0 ≤ h) :
      MeasurableSet[branchingPast e s T ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}) := by
    exact measurable_liveSplit_cut e s U V ⟨h, hh⟩
  have hAJ : ∀ ω ∈ A, ∃ h : ℝ, τ ω = h ∧ 0 ≤ h ∧
      (∀ i, i ∈ (Finset.univ : Finset (Fin 2)) ↔ 0 < taggedFragmentLength (e ω) (T i ω) h) ∧
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        T j ω ∈ taggedCell (e ω) (T i ω) h ↔ i = j := by
    rintro ω ⟨⟨hu, hv, hne, h₁, h₂⟩, ha, _⟩
    rw [max_eq_right ha.le] at h₁ h₂
    have H := twoTagStoppedBarrier_identity_partition (e ω) (U ω) (V ω)
      ⟨hu, hv, hne, h₁, h₂⟩ ha
    have hbar := (twoTagStoppedBarrier_separates_at_positive_minimum (e ω) (U ω) (V ω)
      ⟨hu, hv, hne, h₁, h₂⟩ ha).1
    refine ⟨(τ ω).toReal, ?_, ?_, H.1, fun i _ j _ => H.2 i j⟩
    · simp only [τ, hbar, EReal.toReal_coe]
    · simpa only [τ, hbar, EReal.toReal_coe] using ha.le
  obtain ⟨hT, hTi⟩ := t155_pairTags_hasLaw_and_indep U V hU hV hUV _ hUVind
  let Y₀ := fun ω => childPair (e ω) (s ω) (U ω) (V ω)
  have htests : ∀ C, MeasurableSet C → ∀ φ : ChildState × ChildState → ℝ≥0∞, Measurable φ →
      ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y₀ ω) ∂P =
        P (A ∩ {ω | X ω ∈ C}) * ∫⁻ z, φ (draw z) ∂sampleLaw μ := by
    intro C hC φ hφ
    let g := fun y : J → ExcursionState × ℝ =>
      φ (projectChild (y (idx 0)), projectChild (y (idx 1)))
    have hg : Measurable g := hφ.comp
      ((measurable_projectChild.comp (measurable_pi_apply _)).prodMk
       (measurable_projectChild.comp (measurable_pi_apply _)))
    exact apply_T128_to_twoTag_goodBranch_subset P p hp0 hp1 e s T he_meas he hs hes
      (@Gates.excursion_strong_branching)
      hT hTi τ hτ Finset.univ id A {ω | X ω ∈ C} hA hAτ (hC.preimage hX)
      (fun h hh => measurableSet_t155_twoTagStoppedCellLengths_stratum e s U V h hh C hC)
      hAJ g hg
  have hy := aemeasurable_t155_twoTagStoppedChildVector P e s U V hem hs.aemeasurable
    hUm hVm (measurable_t155_twoTagStoppedBarrierHeight e U V hem hUm hVm)
  have hY₀ : AEMeasurable Y₀ P :=
    (measurable_projectChild.comp_aemeasurable
      ((measurable_pi_apply (0 : Fin 2)).comp_aemeasurable hy)).prodMk
    (measurable_projectChild.comp_aemeasurable
      ((measurable_pi_apply (1 : Fin 2)).comp_aemeasurable hy))
  let Y := hY₀.mk Y₀
  have hY : Measurable Y := hY₀.measurable_mk
  have heq : Y₀ =ᵐ[P] Y := hY₀.ae_eq_mk
  refine ⟨Y, hY, heq.symm, ?_⟩
  have hsf : SFinite ((sampleLaw μ).map draw) := by rw [draw_law]; infer_instance
  have H := t155_branch_product_from_T128_tests_of_restricted_marginal
    P A X Y (sampleLaw μ) draw hX (hX.prodMk hY) draw_meas
    (t155_T128_tests_congr_ae_child P A X Y₀ Y (sampleLaw μ) draw hA hX heq htests)
  rw [draw_law] at H
  exact H

end

end LISPowerLaw.Proofs.Paper.Asymptotics

end
