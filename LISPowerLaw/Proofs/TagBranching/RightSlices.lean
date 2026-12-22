module

public import LISPowerLaw.Proofs.TagBranching.HeightLaw
public import LISPowerLaw.Proofs.TagBranching.ChildLimit
public import LISPowerLaw.Proofs.TagBranching.OutsideContinuity
public import LISPowerLaw.Proofs.TagBranching.ZeroHeight

/-! Recover individual height slices from all interval integrals, using only bounded continuous
coordinate tests. Cross multiplication against the zero-height slice avoids dividing by a
possibly vanishing survival probability. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


structure UnitTest {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (f : α → ℝ≥0∞) : Prop where
  meas : Measurable f
  cont : Continuous f
  bound : ∀ x, f x ≤ 1

theorem unitTest_one {α : Type*} [MeasurableSpace α] [TopologicalSpace α] :
    UnitTest (fun _ : α => (1 : ℝ≥0∞)) := ⟨measurable_const, continuous_const, fun _ => le_rfl⟩

theorem UnitTest.fin {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {f : α → ℝ≥0∞} (hf : UnitTest f) (x : α) : f x ≠ ∞ :=
  ne_of_lt ((hf.bound x).trans_lt ENNReal.one_lt_top)

private theorem right_le {a : ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : Tendsto f (𝓝[>] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[>] a) (𝓝 (g a)))
    (he : ∀ b : ℝ, a < b → (∫⁻ x in Set.Ioo a b, f x) = ∫⁻ x in Set.Ioo a b, g x) :
    g a ≤ f a := by
  by_contra! h
  obtain ⟨c, hfc, hcg⟩ := exists_between h
  obtain ⟨d, hcd, hdg⟩ := exists_between hcg
  obtain ⟨b, hab, hb⟩ := (nhdsGT_basis a).eventually_iff.mp
    ((hf.eventually (gt_mem_nhds hfc)).and (hg.eventually (lt_mem_nhds hdg)))
  have hv : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have ht : volume (Set.Ioo a b) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hlt : (∫⁻ _ in Set.Ioo a b, c) < ∫⁻ _ in Set.Ioo a b, d := by
    rw [setLIntegral_const, setLIntegral_const]
    exact ENNReal.mul_lt_mul_left hv ht hcd
  exact (ne_of_lt ((setLIntegral_mono' measurableSet_Ioo
    (fun x hx => (hb hx).1.le)).trans_lt (hlt.trans_le
      (setLIntegral_mono' measurableSet_Ioo (fun x hx => (hb hx).2.le))))) (he b hab)

theorem right_cross {a : ℝ} {f g : ℝ → ℝ≥0∞} {c d : ℝ≥0∞}
    (hf : Tendsto f (𝓝[>] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[>] a) (𝓝 (g a)))
    (hc : c ≠ ∞) (hd : d ≠ ∞)
    (he : ∀ b : ℝ, a < b → (∫⁻ x in Set.Ioo a b, f x) * c =
      (∫⁻ x in Set.Ioo a b, g x) * d) :
    f a * c = g a * d := by
  have h1 := ((ENNReal.continuous_mul_const hc).tendsto _).comp hf
  have h2 := ((ENNReal.continuous_mul_const hd).tendsto _).comp hg
  have hh (b : ℝ) (hb : a < b) :
      (∫⁻ x in Set.Ioo a b, f x * c) = ∫⁻ x in Set.Ioo a b, g x * d := by
    rw [lintegral_mul_const' _ _ hc, lintegral_mul_const' _ _ hd, he b hb]
  exact le_antisymm (right_le h2 h1 fun b hb => (hh b hb).symm) (right_le h1 h2 hh)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (hm : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P)
    (hi : IndepFun (fun ω t => e ω t) U P)
    {φ : ChildSpace → ℝ≥0∞} {ψ : OutsideSpace → ℝ≥0∞}

def liveProduct (e : C(I, ℝ)) (t : I) (h : ℝ) (φ : ChildSpace → ℝ≥0∞)
    (ψ : OutsideSpace → ℝ≥0∞) : ℝ≥0∞ :=
  if h < e t then φ (childPath e t h, childTag e t h) * ψ (outside e t h) else 0

include hm hU in
theorem slice_representation (hφ : Measurable φ) (hψ : Measurable ψ) (h : ℝ) :
    slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ ψ h =
      ∫⁻ ω, liveProduct (e ω) (U ω) h φ ψ ∂P ∧
    AEMeasurable (fun ω => liveProduct (e ω) (U ω) h φ ψ) P := by
  let X : Ω → ChildSpace := fun ω => (e ω, U ω)
  have hX := aemeasurable_rawPathTag_of_uniformTag e U hm hU
  let F : ChildSpace → ℝ≥0∞ := fun z => testAt φ (fun p => ψ p.2) z h
  have hf : Measurable F := (measurable_testAt hφ (hψ.comp measurable_snd)).comp
    (measurable_id.prodMk measurable_const)
  have hs : NullMeasurableSet {ω | h < tagValue (X ω)} P :=
    hX.nullMeasurableSet_preimage (measurableSet_lt measurable_const measurable_tagValue)
  have hEq : {ω | h < tagValue (X ω)}.indicator (fun ω => F (X ω)) =ᵐ[P]
      fun ω => liveProduct (e ω) (U ω) h φ ψ := by
    filter_upwards [ae_uniformTag_interior U hU] with ω ht
    by_cases hl : h < e ω (U ω)
    · simp only [Set.indicator, Set.mem_ofPred_eq, X, tagValue, decodePath_coe, hl, ite_true,
        liveProduct, F, testAt, rationalChildProxy_eq_childCoordinates_of_active _ _ _ ht hl,
        rationalOutsideProxy_eq_outside_of_active _ _ _ ht hl]
    · simp [Set.indicator, X, tagValue, liveProduct, hl]
  refine ⟨?_, ((hf.comp_aemeasurable hX).indicator₀ hs).congr hEq⟩
  exact (raw_slice hX hf h).trans ((lintegral_indicator₀ hs _).symm.trans (lintegral_congr_ae hEq))

theorem liveProduct_bound (hφ : UnitTest φ) (hψ : UnitTest ψ)
    (f : C(I, ℝ)) (t : I) (h : ℝ) : liveProduct f t h φ ψ ≤ 1 := by
  unfold liveProduct
  split
  · exact mul_le_one (hφ.bound _) (hψ.bound _)
  · exact zero_le_one

include hm hU in
theorem slice_right (hφ : UnitTest φ) (hψ : UnitTest ψ) (h : ℝ) :
    let F := slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ ψ
    Tendsto F (𝓝[>] h) (𝓝 (F h)) := by
  have hr := slice_representation e U hm hU hφ.meas hψ.meas
  have heq : slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ ψ =
      fun k => ∫⁻ ω, liveProduct (e ω) (U ω) k φ ψ ∂P := funext fun k => (hr k).1
  dsimp only
  rw [heq]
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 1)
    (Eventually.of_forall fun k => (hr k).2)
    (Eventually.of_forall fun k => Eventually.of_forall fun ω =>
      liveProduct_bound hφ hψ (e ω) (U ω) k) (by simp) ?_
  filter_upwards [ae_uniformTag_interior U hU] with ω ht
  by_cases hl : h < e ω (U ω)
  · have h1 := (hφ.cont.tendsto _).comp (tendsto_childPair_from_above (e ω) (U ω) h ht hl)
    have h2 := (hψ.cont.tendsto _).comp (tendsto_outside_from_above (e ω) (U ω) h ht hl)
    rw [liveProduct, ite_eq_left hl]
    apply (ENNReal.Tendsto.mul h1 (.inr (hψ.fin _)) h2 (.inr (hφ.fin _))).congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hl)] with k hk
    exact (ite_eq_left (show k < e ω (U ω) from hk)).symm
  · rw [liveProduct, ite_eq_right hl]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (ite_eq_right (not_lt.mpr ((not_lt.mp hl).trans (le_of_lt hk)))).symm

include hm hU in
theorem slice_bound (hφ : UnitTest φ) (hψ : UnitTest ψ) (h : ℝ) :
    slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ ψ h ≤ 1 := by
  rw [(slice_representation e U hm hU hφ.meas hψ.meas h).1]
  exact (lintegral_mono (g := fun _ => 1)
    (fun ω => liveProduct_bound hφ hψ (e ω) (U ω) h)).trans (by simp)

include hm he hU in
theorem slice_zero (hφ : Measurable φ) :
    slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ (fun _ => 1) 0 =
      ∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P := by
  rw [(slice_representation e U hm hU hφ measurable_const 0).1]
  apply lintegral_congr_ae
  filter_upwards [ae_tag_interior_and_positive P e U hm he hU,
    LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e hm he] with ω ht hp
  rw [liveProduct, ite_eq_left ht.2,
    childPair_zero_eq_original _ _ ht.1 (fun v hv => hp v hv.1 hv.2), mul_one]

include hm he hU hi in
theorem slice_factor (hφ : UnitTest φ) (hψ : UnitTest ψ) {h : ℝ} (hh : 0 < h) :
    let μ := P.map (fun ω => ((e ω : I → ℝ), U ω))
    slice μ φ ψ h = (∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P) * slice μ (fun _ => 1) ψ h := by
  let μ := P.map (fun ω => ((e ω : I → ℝ), U ω))
  let u : ChildSpace → ℝ≥0∞ := fun _ => 1
  let v : OutsideSpace → ℝ≥0∞ := fun _ => 1
  obtain ⟨A, B, hAB⟩ := excursion_windows_factor e U he hU hi
  have hb {f : ChildSpace → ℝ≥0∞} (hf : UnitTest f) (a : ℝ) :
      (∫⁻ k in Set.Ioo 0 a, slice μ f v k) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1)
      (fun k => slice_bound e U hm hU hf unitTest_one k)) ?_)
    simp [Real.volume_Ioo]
  have hc (a : ℝ) : slice μ φ ψ h * (∫⁻ k in Set.Ioo 0 a, slice μ u v k) =
      slice μ u ψ h * (∫⁻ k in Set.Ioo 0 a, slice μ φ v k) := by
    apply right_cross (slice_right e U hm hU hφ hψ h)
      (slice_right e U hm hU unitTest_one hψ h) (hb unitTest_one a) (hb hφ a)
    intro b _
    have hs : Set.Ioo h b ⊆ Set.Ioi 0 := fun _ hx => hh.trans hx.1
    have ht : Set.Ioo 0 a ⊆ Set.Ioi 0 := fun _ hx => hx.1
    unfold μ v
    rw [hAB hφ.meas hψ.meas measurableSet_Ioo hs,
      hAB (φ := fun _ => 1) (ψ := fun _ => 1) measurable_const measurable_const measurableSet_Ioo ht,
      hAB (φ := fun _ => 1) measurable_const hψ.meas measurableSet_Ioo hs,
      hAB (ψ := fun _ => 1) hφ.meas measurable_const measurableSet_Ioo ht]
    ac_rfl
  have ht : slice μ u v 0 * slice μ φ ψ h = slice μ φ v 0 * slice μ u ψ h := by
    apply right_cross (slice_right e U hm hU unitTest_one unitTest_one 0)
      (slice_right e U hm hU hφ unitTest_one 0)
      (ne_of_lt ((slice_bound e U hm hU hφ hψ h).trans_lt ENNReal.one_lt_top))
      (ne_of_lt ((slice_bound e U hm hU unitTest_one hψ h).trans_lt ENNReal.one_lt_top))
    intro a _
    exact (mul_comm _ _).trans ((hc a).trans (mul_comm _ _))
  dsimp only
  simpa only [μ, u, v, slice_zero e U hm he hU hφ.meas,
    slice_zero e U hm he hU (φ := fun _ => 1) measurable_const,
    lintegral_const, measure_univ, mul_one, one_mul] using ht

end

end LISPowerLaw.Proofs.TagBranching

end
