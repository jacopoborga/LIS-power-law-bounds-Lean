module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Sampling
public import LISPowerLaw.Proofs.Subordinator.JumpMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set Subordinator

def lattice (r : ℝ) : Set ℝ := {x | ∃ n : ℤ, x = n * r}

theorem lattice_closed {r : ℝ} (hr : 0 < r) : IsClosed (lattice r) := by
  have he : lattice r = (fun x : ℝ => x / r) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    simp [lattice, eq_div_iff hr.ne', eq_comm]
  rw [he]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

theorem lattice_gap {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hl : y ∈ lattice r) :
    r ≤ y := by
  obtain ⟨n, rfl⟩ := hl
  have hn : 0 < n := by exact_mod_cast pos_of_mul_pos_left hy hr.le
  exact le_mul_of_one_le_left hr.le (by exact_mod_cast (show 1 ≤ n by omega))

theorem lattice_path {f : ℝ≥0 → ℝ} (hc : ∀ t, ContinuousWithinAt f (Ici t) t)
    {r : ℝ} (hr : 0 < r)
    (ha : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), f x.toNNReal ∈ lattice r) :
    ∀ t, f t ∈ lattice r := by
  intro t
  by_contra hn
  obtain ⟨v,hv,hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((hc t).tendsto ((lattice_closed hr).isOpen_compl.mem_nhds hn))
  have hpos : volume (Ioo (t : ℝ) (v : ℝ)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv))).ne'
  obtain ⟨x,hx,hfx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae_restrict_of_subset (show Ioo (t : ℝ) v ⊆ Ioi (0 : ℝ)
      from fun _ hw => t.coe_nonneg.trans_lt hw.1) ha)
  have he : x.toNNReal ∈ Ico t v := by
    rw [mem_Ico, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (t.coe_nonneg.trans hx.1.le)]
    exact ⟨hx.1.le, hx.2⟩
  exact hs he hfx

theorem lattice_no_drift {f : ℝ≥0 → ℝ} (hz : f 0 = 0) (hm : Monotone f)
    (hc : ∀ t, ContinuousWithinAt f (Ici t) t) {r : ℝ} (hr : 0 < r)
    (hl : ∀ t : ℝ≥0, (d : ℝ) * t.val + f t ∈ lattice r) : d = 0 := by
  by_contra hd
  have h0 : 0 < (d : ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_ne bot_le (Ne.symm hd))
  have ht : ContinuousWithinAt (fun t : ℝ≥0 => (d : ℝ) * t + f t) (Ici 0) 0 :=
    (continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).add (hc 0)
  obtain ⟨v,hv,hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (ht.tendsto (gt_mem_nhds (by simpa [hz] using hr :
      (d : ℝ) * ((0 : ℝ≥0) : ℝ) + f 0 < r)))
  obtain ⟨t,ht,htv⟩ := exists_between (show (0 : ℝ≥0) < v from hv)
  have hpos := add_pos_of_pos_of_nonneg (mul_pos h0 (NNReal.coe_pos.mpr ht))
    (show 0 ≤ f t by rw [← hz]; exact hm ht.le)
  exact (lattice_gap hr hpos (hl t)).not_gt (hs (show t ∈ Ico 0 v from ⟨ht.le,htv⟩))

theorem lattice_no_jumps {f : ℝ≥0 → ℝ} (hm : Monotone f)
    {r : ℝ} (hr : 0 < r) (hl : ∀ t, f t ∈ lattice r)
    {B : Set (ℝ≥0 × Ioi (0 : ℝ))} (hB : MeasurableSet B)
    (hbad : ∀ z ∈ B, (z.2 : ℝ) ∉ lattice r) :
    pathJumpMeasure f B = 0 := by
  classical
  rw [pathJumpMeasure_apply _ _ hB]
  rw [tsum_eq_zero_iff]
  intro s
  apply ite_eq_right
  intro hs
  apply hbad _ hs
  have : NeBot (𝓝[<] s.val) := nhdsLT_neBot_of_exists_lt ⟨0,s.2.1⟩
  have hleft := (lattice_closed hr).mem_of_tendsto (hm.tendsto_leftLim s.val)
    (Eventually.of_forall hl)
  obtain ⟨i,hi⟩ := hl s.val
  obtain ⟨j,hj⟩ := hleft
  refine ⟨i-j, ?_⟩
  change f s.val - Function.leftLim f s.val = _
  rw [hi,hj,Int.cast_sub,sub_mul]

variable [SigmaFinite ν] (h : IsSubordinatorLM η P ν)

include h in
theorem levy_lattice {r : ℝ} (hr : 0 < r)
    (hl : ∀ᵐ ω ∂P, ∀ t, η t ω ∈ lattice r) :
    ν {z | ∀ n : ℤ, (z : ℝ) ≠ n * r} = 0 := by
  let A := {z : Ioi (0 : ℝ) | ∀ n : ℤ, (z : ℝ) ≠ n * r}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun measurable_subtypeVal measurable_const).compl
  obtain ⟨hN,hm⟩ := pathJumpMeasure_isLaplacePRM h
  have he := PoissonRM.IsLaplacePRM.integral_measure_apply hN hm
    ((measurableSet_Iic (a := (1 : ℝ≥0))).prod hA)
  rw [Measure.prod_prod, PoissonTime.lebesgueNNRealM_Iic, ENNReal.coe_one, one_mul] at he
  refine he.symm.trans ?_
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) (by simp)
  filter_upwards [h.2.1,hl] with ω hw hw'
  apply lattice_no_jumps hw.2.1 hr hw' (measurableSet_Iic.prod hA)
  rintro z hz ⟨n,hn⟩
  exact hz.2 n hn

include h in
theorem sampled_nonlattice (hm : ∀ t, Measurable (η t))
    (hn : IsNonArithmeticLevyPair d ν)
    (hi : Integrable (fun z : Ioi (0 : ℝ) => (z : ℝ)) ν) (r : ℝ) (hr : 0 < r) :
    sampled η P d 1 {y | ∀ n : ℤ, y ≠ n * r} ≠ 0 := by
  intro he
  have ha : ∀ᵐ y ∂sampled η P d 1, y ∈ lattice r := by
    rw [ae_iff]
    simpa [lattice] using he
  unfold sampled at ha
  rw [ae_map_iff (p := fun y => y ∈ lattice r) (joint_meas hm d).aemeasurable (lattice_closed hr).measurableSet,
    ae_withDensity_iff (by fun_prop)] at ha
  have hs : ∀ᵐ ω ∂P, ∀ t, translated η d t ω ∈ lattice r := by
    filter_upwards [h.2.1,joint_eq h d,Measure.ae_ae_of_ae_prod ha] with ω hw heq hw'
    apply lattice_path (f := fun t => translated η d t ω) (fun t =>
      (continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).add
        (hw.2.2 t)) hr
    filter_upwards [hw', ae_restrict_mem measurableSet_Ioi] with t ht ht'
    rw [← heq t (le_of_lt ht')]
    exact ht (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have := h.1
  obtain ⟨ω,hw,hl⟩ := (h.2.1.and hs).exists
  have hd := lattice_no_drift (d := d) hw.1 hw.2.1 hw.2.2 hr hl
  subst d
  have hl' : ∀ᵐ ω ∂P, ∀ t, η t ω ∈ lattice r := by simpa [translated] using hs
  have hz := levy_lattice h hr hl'
  rcases hn with hn | hn | hn
  · exact lt_irrefl _ hn
  · have hal : ∀ᵐ z : Ioi (0 : ℝ) ∂ν, (z : ℝ) ∈ lattice r := by
      rw [ae_iff]
      simpa [lattice] using hz
    have hconst : Integrable (fun _ => r) ν :=
      hi.mono' (by fun_prop) (hal.mono fun z hz' => by
        rw [Real.norm_of_nonneg hr.le]
        exact lattice_gap hr z.2 hz')
    exact (integrable_const_iff_isFiniteMeasure hr.ne').mp hconst |>.measure_univ_lt_top.ne hn
  · exact hn r hr hz

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

