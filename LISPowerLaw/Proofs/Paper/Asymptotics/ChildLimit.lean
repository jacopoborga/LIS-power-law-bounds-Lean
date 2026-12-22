module

public import LISPowerLaw.Proofs.Paper.Asymptotics.ReverseScaling
public import LISPowerLaw.Proofs.Paper.Asymptotics.Survival

/-!
For fixed positive lengths, factor the normalized child probability into
two one-tag ratios and the inverse product of lengths. The same inverse
product dominates every ratio, allowing integration against the stopped law.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching
open scoped unitInterval ENNReal NNReal

theorem ratio_tendsto {f : Set.Ioi (0 : ℝ) → ℝ} {c l : ℝ} (hc : 0 < c)
    (h : Asymptotics.IsEquivalent atBot f (fun ε => c * (ε : ℝ) ^ l)) :
    Tendsto (fun ε => f ε / (ε : ℝ) ^ l) atBot (𝓝 c) := by
  have h' := (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun ε => (mul_pos hc (Real.rpow_pos_of_pos ε.2 l)).ne')).mp h
  have H := h'.mul_const c
  rw [one_mul] at H
  apply H.congr'
  filter_upwards with ε
  simp only [Pi.div_apply]
  rw [mul_comm c, ← div_div, div_mul_cancel₀ _ hc.ne']

theorem equivalent_of_ratio {f : Set.Ioi (0 : ℝ) → ℝ} {c l : ℝ} (hc : 0 < c)
    (h : Tendsto (fun ε => f ε / (ε : ℝ) ^ l) atBot (𝓝 c)) :
    Asymptotics.IsEquivalent atBot f (fun ε => c * (ε : ℝ) ^ l) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun ε => (mul_pos hc (Real.rpow_pos_of_pos ε.2 l)).ne')).mpr
  have H := h.div_const c
  rw [div_self hc.ne'] at H
  apply H.congr'
  filter_upwards with ε
  simp only [Pi.div_apply, div_div]
  ring

theorem measurable_bothChildren (A : ChildTest) (hA : MeasurableSet {w | A w}) (ε : ℝ) :
    MeasurableSet (bothChildren A ε) :=
  ((measurableSet_lt measurable_const measurable_fst.fst).inter
    (measurableSet_lt measurable_const measurable_fst.snd)).inter
    (measurableSet_t155_two_child_variable_scaled_event A hA Prod.fst Prod.snd
      measurable_fst measurable_snd ε)

noncomputable def rescale (x : ℝ) (hx : 0 < x) (ε : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(ε : ℝ) / x, div_pos ε.2 hx⟩

theorem tendsto_rescale (x : ℝ) (hx : 0 < x) : Tendsto (rescale x hx) atBot atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_le_atBot (⟨b * x, mul_pos b.2 hx⟩ : Set.Ioi (0 : ℝ))] with ε hε
  exact (div_le_iff₀ hx).mpr hε

theorem child_product_limit (M : Measure (ℝ × ℝ)) [IsFiniteMeasure M]
    (Q : Measure ChildState) [IsProbabilityMeasure Q]
    (A : ChildTest) (hA : MeasurableSet {w | A w})
    (p₁ : Set.Ioi (0 : ℝ) → ℝ≥0∞) (l c : ℝ)
    (hQ : ∀ δ : Set.Ioi (0 : ℝ), Q {z | A ((z.1.1, (z.1.2, z.2)), (δ : ℝ))} = p₁ δ)
    (hbound : ∀ ε, p₁ ε ≤ ENNReal.ofReal ((ε : ℝ) ^ l))
    (hlim : Tendsto (fun ε => (p₁ ε).toReal / (ε : ℝ) ^ l) atBot (𝓝 c))
    (hpos : ∀ᵐ x ∂M, 0 < x.1 ∧ 0 < x.2)
    (hint : (∫⁻ x, splitWeight l x ∂M) < ⊤) :
    Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
      ((M.prod (Q.prod Q)) (bothChildren A ε)).toReal / (ε : ℝ) ^ (2 * l))
      atBot (𝓝 (∫ x, c * c * (splitWeight l x).toReal ∂M)) := by
  let G := fun (ε : Set.Ioi (0 : ℝ)) (x : ℝ × ℝ) =>
    (Q.prod Q) (Prod.mk x ⁻¹' bothChildren A ε)
  have hG (ε) : Measurable (G ε) := measurable_measure_prodMk_left (measurable_bothChildren A hA ε)
  let R := fun ε => (p₁ ε).toReal / (ε : ℝ) ^ l
  have hR (ε) : R ε ≤ 1 := by
    have hp := Real.rpow_pos_of_pos ε.2 l
    unfold R
    rw [div_le_iff₀ hp, one_mul]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound ε)).trans_eq
      (ENNReal.toReal_ofReal hp.le)
  let F := fun ε x => (G ε x).toReal / (ε : ℝ) ^ (2 * l)
  have factor (ε : Set.Ioi (0 : ℝ)) (x : ℝ × ℝ) (hx : 0 < x.1 ∧ 0 < x.2) :
      F ε x = R (rescale x.1 hx.1 ε) * R (rescale x.2 hx.2 ε) * (splitWeight l x).toReal := by
    have hset : Prod.mk x ⁻¹' bothChildren A ε =
        {z | childSurvives A ε x.1 z} ×ˢ {z | childSurvives A ε x.2 z} := by
      ext z
      simp only [Set.mem_preimage, bothChildren, Set.mem_ofPred_eq, hx, true_and, Set.mem_prod]
    have heq : G ε x = p₁ (rescale x.1 hx.1 ε) * p₁ (rescale x.2 hx.2 ε) := by
      unfold G
      rw [hset, Measure.prod_prod]
      exact congrArg₂ (· * ·) (hQ (rescale x.1 hx.1 ε)) (hQ (rescale x.2 hx.2 ε))
    unfold F R splitWeight
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (mul_pos hx.1 hx.2).le _), div_mul_div_comm]
    have hw := Real.rpow_pos_of_pos (mul_pos hx.1 hx.2) (-l)
    simp only [rescale, rpow_two_child_ratios_factor _ _ _ _ ε.2 hx.1 hx.2]
    rw [← div_div, div_mul_cancel₀ _ hw.ne']
  have hconv : Tendsto (fun ε => ∫ x, F ε x ∂M) atBot
      (𝓝 (∫ x, c * c * (splitWeight l x).toReal ∂M)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (splitWeight l x).toReal)
      (Eventually.of_forall fun ε => ((hG ε).ennreal_toReal.div_const _).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ?_)
      (integrable_toReal_of_lintegral_ne_top (measurable_splitWeight l).aemeasurable hint.ne) ?_
    · filter_upwards [hpos] with x hx
      have hn : 0 ≤ F ε x := div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ε.2.le _)
      rw [Real.norm_of_nonneg hn, factor ε x hx]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        ((mul_le_of_le_one_left (div_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (rescale x.2 hx.2 ε).2.le _)) (hR _)).trans (hR _))
    · filter_upwards [hpos] with x hx
      refine (((hlim.comp (tendsto_rescale x.1 hx.1)).mul
        (hlim.comp (tendsto_rescale x.2 hx.2))).mul_const _).congr' ?_
      exact Eventually.of_forall fun ε => (factor ε x hx).symm
  refine hconv.congr' (Eventually.of_forall fun ε => ?_)
  dsimp only [F]
  rw [integral_div, integral_toReal (hG ε).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    Measure.prod_apply (measurable_bothChildren A hA ε)]

end LISPowerLaw.Proofs.Paper.Asymptotics

end
