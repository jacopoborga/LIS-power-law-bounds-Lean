module

public import LISPowerLaw.Proofs.Paper.Asymptotics.SurvivalVolume

/-!
Compute the child law at every threshold, then integrate the normalized
probabilities against the stopped length distribution. The same-cell error
vanishes after division, and the squared one-point function gives positivity.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching
open scoped unitInterval ENNReal NNReal

theorem child_survival_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hem : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hi : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (A : ChildTest) (hA : MeasurableSet {w | A w})
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (δ : Set.Ioi (0 : ℝ)) :
    ((P.map (fun ω => fullState (e ω) (s ω))).prod (volume : Measure I))
      {z | A ((z.1.1, (z.1.2, z.2)), (δ : ℝ))} =
      P {ω | survives (e ω) (s ω) (U ω) δ} := by
  have hX := aemeasurable_t155_randomFullCellState P e s hem hs
  have hi' := indepFun_t155_fullCellState_of_raw_indep e s U hi
  have hl := hi'.hasLaw_prod (hasLaw_map hX) hU
  have hm : Measurable (fun z : ChildState => ((z.1.1, (z.1.2, z.2)), (δ : ℝ))) := by fun_prop
  refine (hl.measure_eq (hA.preimage hm)).symm.trans ?_
  apply congrArg P
  ext ω
  exact (htrace (e ω) _ (U ω) δ).trans
    (t155_taggedSurvival_eq_of_fullCellRelation (e ω) (s ω) (U ω) δ).symm

theorem pair_squeeze (p₁ p₂ B : Set.Ioi (0 : ℝ) → ℝ≥0∞) (l c d : ℝ)
    (hl : l < 1 / 2) (hc : 0 < c)
    (h₁ : Tendsto (fun ε => (p₁ ε).toReal / (ε : ℝ) ^ l) atBot (𝓝 c))
    (hB : Tendsto (fun ε => (B ε).toReal / (ε : ℝ) ^ (2 * l)) atBot (𝓝 d))
    (hf : ∀ ε, p₂ ε ≠ ⊤)
    (hlo : ∀ ε, (p₁ ε).toReal ^ 2 ≤ (p₂ ε).toReal)
    (hs : ∀ ε, B ε ≤ p₂ ε ∧ p₂ ε ≤ B ε + ENNReal.ofReal ((ε : ℝ) ^ (1 + l))) :
    0 < d ∧ Asymptotics.IsEquivalent atBot (fun ε => (p₂ ε).toReal)
      (fun ε => d * (ε : ℝ) ^ (2 * l)) := by
  have ht : Tendsto (fun ε : Set.Ioi (0 : ℝ) => (ε : ℝ)) atBot (𝓝 0) :=
    (tendsto_comp_coe_Ioi_atBot (f := id)).mpr nhdsWithin_le_nhds
  have hsmall : Tendsto (fun ε : Set.Ioi (0 : ℝ) => (ε : ℝ) ^ (1 + l - 2 * l))
      atBot (𝓝 0) := by
    have hpos : 0 < 1 + l - 2 * l := by linarith
    exact ht.rpow_const_nhds_zero hpos
  have hupper := hB.add hsmall
  rw [add_zero] at hupper
  have hlim : Tendsto (fun ε => (p₂ ε).toReal / (ε : ℝ) ^ (2 * l)) atBot (𝓝 d) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hB hupper
    · intro ε
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (hf ε) (hs ε).1)
        (Real.rpow_nonneg ε.2.le _)
    · intro ε
      have hfin := ne_top_of_le_ne_top (hf ε) (hs ε).1
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨hfin, ENNReal.ofReal_ne_top⟩) (hs ε).2
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
        (Real.rpow_nonneg ε.2.le _)] at h
      simp only [Real.rpow_sub ε.2, ← add_div]
      exact div_le_div_of_nonneg_right h (Real.rpow_nonneg ε.2.le _)
  have hd : c ^ 2 ≤ d := by
    refine le_of_tendsto_of_tendsto (h₁.pow 2) hlim (Eventually.of_forall fun ε => ?_)
    dsimp only
    rw [div_pow, two_mul, Real.rpow_add ε.2, ← sq]
    exact div_le_div_of_nonneg_right (hlo ε) (sq_nonneg _)
  have hd' := (pow_pos hc 2).trans_le hd
  exact ⟨hd', equivalent_of_ratio hd' hlim⟩

theorem measurable_pair_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
    ∃ d : ℝ, 0 < d ∧ Asymptotics.IsEquivalent atBot
      (fun ε => (pairProb P e s U V ε).toReal)
      (fun ε => d * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  let l := lambdaLower ⟨p, hp0, hp1⟩
  let X := fun ω => splitLengths (e ω) (U ω) (V ω)
  let R := P.restrict {ω | liveSplit (e ω) (s ω) (U ω) (V ω)}
  let M := R.map X
  let μ := P.map fun ω => fullState (e ω) (s ω)
  let Q := μ.prod (volume : Measure I)
  let p₁ := fun ε => P {ω | survives (e ω) (s ω) (U ω) ε}
  have hem := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_t155_randomFullCellState P e s hem
      hs.aemeasurable)).2 inferInstance
  have hQ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hX : Measurable X := measurable_t155_twoTagStoppedCellLengths e U V hem hUm hVm
  have hpos : ∀ᵐ x ∂M, 0 < x.1 ∧ 0 < x.2 := by
    apply (ae_map_iff hX.aemeasurable ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr
    apply ae_restrict_of_ae
    filter_upwards [ae_t155_good_branch P e s U V he_meas he hs.aemeasurable
      hU hV hUV hUVind] with ω hg
    obtain ⟨ha, hu, hv, _⟩ := t155_split_facts _ _ _ hg.1 hg.2
    simp only [X, splitLengths, ha]
    exact ⟨ENNReal.toReal_pos (FragmentCells.volume_taggedCell_pos hu).ne' (measure_ne_top _ _),
      ENNReal.toReal_pos (FragmentCells.volume_taggedCell_pos hv).ne' (measure_ne_top _ _)⟩
  have hint : (∫⁻ x, splitWeight l x ∂M) < ⊤ := by
    unfold M
    rw [lintegral_map (measurable_splitWeight l) hX]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
      (t155_inverse_moment P p hp0 hp1 e s U V he_meas he hs hes hU hV hUV hUVind
        (@Gates.prop2_3_law_tagged) (@Gates.taggedXi_compensation))
  obtain ⟨A, hA, htrace⟩ := exists_measurable_fullCellRelation_survival_extension
    Gates.W2.survival_measurableSet
  have hi := (twoTag_indep_state hUVind).1
  obtain ⟨c, hc, hslim⟩ := prop3_1_asymptotics p hp0 hp1
  obtain ⟨hub, hlim⟩ := hslim P e s U he_meas he hs hes hU hi
  have hone : Tendsto (fun ε => (p₁ ε).toReal / (ε : ℝ) ^ l) atBot (𝓝 c) :=
    ratio_tendsto hc hlim
  have hconv := child_product_limit M Q A hA p₁ l c
    (child_survival_probability P e s U hem hs.aemeasurable hU hi A hA htrace)
    hub hone hpos hint
  obtain ⟨Y, hY, heq, hlaw⟩ := live_joint_law P p hp0 hp1 e s U V he_meas he hs hes
    hU hV hUV hUVind hsm hUm hVm
  refine ⟨_, pair_squeeze p₁ (pairProb P e s U V)
    (fun ε => M.prod (Q.prod Q) (bothChildren A ε)) l c _
    (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.2 hc hone hconv
    (fun _ => measure_ne_top _ _)
    (pair_lower P e s U V he_meas hs.aemeasurable hU hV hUV hUVind) ?_⟩
  intro ε
  have hm := measurable_bothChildren A hA ε
  have hB : M.prod (Q.prod Q) (bothChildren A ε) =
      P {ω | liveSplit (e ω) (s ω) (U ω) (V ω) ∧
        (X ω, childPair (e ω) (s ω) (U ω) (V ω)) ∈ bothChildren A ε} := by
    have hmap : R.map (fun ω => (X ω, Y ω)) = M.prod (Q.prod Q) := hlaw
    rw [← hmap, Measure.map_apply (hX.prodMk hY) hm]
    unfold R
    rw [Measure.restrict_apply (hm.preimage (hX.prodMk hY)), Set.inter_comm]
    apply measure_congr
    filter_upwards [heq] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hω]
  rw [hB]
  exact split_comparison P p hp0 hp1 e s U V he_meas he hs hes hU hV hUV hUVind A htrace ε

end LISPowerLaw.Proofs.Paper.Asymptotics

end
