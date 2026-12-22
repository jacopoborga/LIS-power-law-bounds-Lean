module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Subordinator
public import LISPowerLaw.Proofs.TwoTagBranching.T155Survival

/-! The Lamperti clock bound at a split and the integrated T126 compensation estimate. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

noncomputable section

def splitKernel (l : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 - 2 * l) * z.1) *
    (Real.exp (l * z.2) * (1 - Real.exp (-z.2)) ^ (1 - l)))

theorem measurable_splitKernel (l : ℝ) : Measurable (splitKernel l) := by
  unfold splitKernel
  fun_prop

/-- A single measurable version for all times, obtained by taking the supremum of
the decreasing Laplace paths at a countable dense set of later times. -/
private theorem laplace_version {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsSubordinatorWithLevyMeasure X P levyMeasureTagged)
    (q : ℝ) (hq : 0 ≤ q) :
    ∃ L : Ω × ℝ≥0 → ℝ≥0∞, Measurable L ∧
      ∀ᵐ ω ∂P, ∀ t, L (ω, t) = ENNReal.ofReal (Real.exp (-q * X t ω)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let Y := fun n ω => ENNReal.ofReal (Real.exp (-q * X (d n) ω))
  have hm (n : ℕ) : AEMeasurable (Y n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hX.2.2.2.2 (d n) q hq).1.aemeasurable
  let L := fun z : Ω × ℝ≥0 => ⨆ n, if z.2 < d n then (hm n).mk (Y n) z.1 else 0
  refine ⟨L, Measurable.iSup fun n => Measurable.ite
    (measurableSet_lt measurable_snd measurable_const)
    ((hm n).measurable_mk.comp measurable_fst) measurable_const, ?_⟩
  filter_upwards [hX.2.1, ae_all_iff.mpr (fun n => (hm n).ae_eq_mk)] with ω hω heq
  intro t
  apply le_antisymm
  · apply iSup_le
    intro n
    split_ifs with hn
    · rw [← heq n]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hω.2.1 hn.le) (neg_nonpos.mpr hq)))
    · exact bot_le
  · obtain ⟨v, _, hv, hlim⟩ := Dense.exists_seq_strictAnti_tendsto hd t
    have ht := (hω.2.2 t).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => (hv n).1.le⟩)
    apply le_of_tendsto (ENNReal.tendsto_ofReal
      (Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul (-q))))
    filter_upwards [] with n
    obtain ⟨k, hk⟩ := (hv n).2
    apply le_iSup_of_le k
    rw [ite_eq_left (show t < d k by rw [hk]; exact (hv n).1), ← heq k]
    simp only [Function.comp_apply, Y, hk, le_refl]

theorem t155_compensated_integral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (hX : IsSubordinatorWithLevyMeasure X P levyMeasureTagged)
    (l : ℝ) (hl : 0 < l) (hl' : l < 1 / 2) :
    (∫⁻ ω, ∫⁻ b, ∫⁻ x, splitKernel l (X b ω, (x : ℝ))
      ∂levyMeasureTagged ∂lebesgueNNReal ∂P) < ⊤ := by
  have := hX.1
  let J := ∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
    (Real.exp (l * (x : ℝ)) * (1 - Real.exp (-(x : ℝ))) ^ (1 - l)) ∂levyMeasureTagged
  have hJ : J ≠ ⊤ := (t155_levy_jump_weight_lintegral_lt_top l hl hl').ne
  obtain ⟨L, hL, hrep⟩ := laplace_version P X hX (1 - 2 * l) (by linarith)
  refine lt_of_eq_of_lt (b := ∫⁻ ω, ∫⁻ t, L (ω, t) * J ∂lebesgueNNReal ∂P) ?_ ?_
  · apply lintegral_congr_ae
    filter_upwards [hrep] with ω hω
    apply lintegral_congr
    intro t
    rw [hω t]
    simp only [splitKernel, ENNReal.ofReal_mul (Real.exp_pos (-(1 - 2 * l) * X t ω)).le]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · rw [lintegral_lintegral_swap (hL.mul measurable_const).aemeasurable]
    refine lt_of_eq_of_lt ?_ (t155_random_laplace_compensation_kernel_lintegral_lt_top
      P X hX l hl hl')
    apply lintegral_congr
    intro t
    rw [lintegral_mul_const' _ _ hJ]
    refine congrArg (· * J) (lintegral_congr_ae ?_)
    filter_upwards [hrep] with ω hω
    exact hω t

private theorem clock_before (f : C(I, ℝ)) (t : I) (h : ℝ) (hh : 0 < h)
    (u : ℝ≥0) (hu : (u : ℝ≥0∞) < taggedLampertiClock f t ⟨h, hh.le⟩) :
    ∃ r : ℝ, r < h ∧ ∃ hr : 0 ≤ r, (u : ℝ≥0∞) < taggedLampertiClock f t ⟨r, hr⟩ := by
  obtain ⟨v, hv, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hh
  have heq : Set.Ioo 0 h = ⋃ n, Set.Ioc 0 (v n) := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun hx => ((hlim.eventually (lt_mem_nhds hx.2)).exists.imp fun n hn =>
      ⟨hx.1, le_of_lt hn⟩), fun ⟨n, hn⟩ => ⟨hn.1, hn.2.trans_lt (hmem n).2⟩⟩
  have hd : Monotone (fun n => Set.Ioc 0 (v n)) :=
    fun _ _ hnm => Set.Ioc_subset_Ioc_right (hv.monotone hnm)
  unfold taggedLampertiClock at hu
  dsimp only at hu
  rw [← restrict_Ioo_eq_restrict_Ioc, heq, setLIntegral_iUnion_of_directed _ hd.directed_le] at hu
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hu
  exact ⟨v n, (hmem n).2, (hmem n).1.le, hn⟩

/-- Just before the atom, the inverse clock stays below the split height. The resulting
one-sided inequality suffices since the kernel decreases with the pre-jump state. -/
theorem t155_prejump_le (f : C(I, ℝ)) (t : I) (h : ℝ) (hh : 0 < h)
    (hf : 0 < taggedFragmentLength f t h)
    (hX : Monotone (fun u => (taggedLampertiXi f t u).toReal))
    (hzero : (taggedLampertiXi f t 0).toReal = 0) :
    Function.leftLim (fun u => (taggedLampertiXi f t u).toReal)
      (taggedLampertiClock f t ⟨h, hh.le⟩).toNNReal ≤
      -Real.log (taggedFragmentLengthLeft f t h) := by
  let b := (taggedLampertiClock f t ⟨h, hh.le⟩).toNNReal
  have hpos := hf.trans_le (FragmentCells.taggedFragmentLength_le_left f t h)
  have hle (r : Set.Iio h) : taggedFragmentLengthLeft f t h ≤ taggedFragmentLength f t r :=
    ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩ r
  rcases eq_or_lt_of_le (show 0 ≤ b from bot_le) with hb | hb
  · refine (hX.leftLim_le hb.ge).trans ?_
    rw [hzero]
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le
      ((hle ⟨0, hh⟩).trans (KillingEstimates.taggedFragmentLength_le_one _ _ _)))
  have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hb⟩
  apply le_of_tendsto (hX.tendsto_leftLim b)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (u : ℝ≥0∞) < taggedLampertiClock f t ⟨h, hh.le⟩ := by
    have H := ENNReal.coe_lt_coe.mpr (show u < b from hu)
    rwa [show (b : ℝ≥0∞) = _ from ENNReal.coe_toNNReal
      (taggedMarkedJumpMeasure_clock_ne_top f t h hh.le hf)] at H
  obtain ⟨r, hr, hr0, hur⟩ := clock_before f t h hh u hu'
  let S := {r : ℝ | ∃ hr : 0 ≤ r, (u : ℝ≥0∞) < taggedLampertiClock f t ⟨r, hr⟩}
  have hlt : sInf S < h := lt_of_le_of_lt (csInf_le
    (show BddBelow S from ⟨0, fun _ hx => hx.choose⟩) ⟨hr0, hur⟩) hr
  have hl := hle ⟨sInf S, hlt⟩
  unfold taggedLampertiXi
  dsimp only
  rw [ite_eq_right (hpos.trans_le hl).ne', EReal.toReal_coe]
  exact neg_le_neg (Real.log_le_log hpos hl)


theorem t155_jump_mass_le (l L F y : ℝ) (hl : l < 1 / 2) (hf : 0 < F)
    (hfl : F < L) (hy : y ≤ -Real.log L) :
    ENNReal.ofReal ((F * (L - F)) ^ (-l)) * ENNReal.ofReal (L - F) ≤
      splitKernel l (y, Real.log L - Real.log F) := by
  let x := Real.log L - Real.log F
  have hx : 0 < x := sub_pos.mpr (Real.log_lt_log hf hfl)
  have hL := hf.trans hfl
  have he : Real.exp (-(-Real.log L + x)) = F := by
    rw [show -(-Real.log L + x) = Real.log F by unfold x; ring, Real.exp_log hf]
  have he' : Real.exp (- -Real.log L) * (1 - Real.exp (-x)) = L - F := by
    rw [mul_sub, mul_one, ← Real.exp_add, show - -Real.log L + -x =
      -(-Real.log L + x) by ring, he, neg_neg, Real.exp_log hL]
  have H := t155_parent_sibling_inverse_power_eq_compensation_weight l (-Real.log L) x hx
  rw [he, he'] at H
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hf (sub_pos.mpr hfl)).le _), H]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (by linarith)))
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))) _))

end

end LISPowerLaw.Proofs.TwoTagBranching

end
