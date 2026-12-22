module

public import LISPowerLaw.Proofs.TagBranching.PastRecovery

/-! Sum over half-open dyadic intervals, testing at the strictly larger right endpoint.
Retain the survival indicator until dominated convergence at the live stopping height. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


def dyadicLevel (n k : ℕ) : ℝ := (k : ℝ) / 2 ^ n

def upperLevel (n : ℕ) (x : ℝ) : ℝ := dyadicLevel n (⌊x * 2 ^ n⌋₊ + 1)

theorem measurable_upperLevel (n : ℕ) : Measurable (upperLevel n) := by
  have hm : Measurable (fun x : ℝ => ⌊x * 2 ^ n⌋₊) := Nat.measurable_floor.comp
    (measurable_id.mul measurable_const)
  exact (measurable_of_countable (fun k => dyadicLevel n (k+1))).comp hm

theorem mem_dyadic_iff (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ Set.Ico (dyadicLevel n k) (dyadicLevel n (k+1)) ↔ ⌊x * 2 ^ n⌋₊ = k := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [Set.mem_Ico, dyadicLevel, dyadicLevel, div_le_iff₀ hp, lt_div_iff₀ hp,
    Nat.floor_eq_iff (mul_nonneg hx hp.le), Nat.cast_add, Nat.cast_one]

theorem tendsto_upperLevel {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => upperLevel n x) atTop (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
    ((mem_dyadic_iff n _ hx).mpr rfl).2⟩
  have ht := NNReal.tendsto_coe.mpr (tendsto_dyadicClock ⟨x,hx⟩)
  have hi := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  simpa [upperLevel, dyadicLevel, dyadicClock, add_div, Function.comp_def] using! ht.add hi

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (hm : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P)
    (hi : IndepFun (fun ω t => e ω t) U P)
    (τ : Ω → ℝ) (hτ0 : ∀ ω, 0 ≤ τ ω) (A : Set Ω) (hA : MeasurableSet A)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[oneTagPast e U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))
    (halive : ∀ ω ∈ A, τ ω < e ω (U ω))
    {φ : ChildSpace → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
include hm hU hτ0 hA hAτ in
theorem dyadic_integral_sum (φ : ChildSpace → ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω in A, liveProduct (e ω) (U ω) (upperLevel n (τ ω)) φ (fun _ => 1) ∂P =
      ∑' k : ℕ, ∫⁻ ω in τ ⁻¹' Set.Ico (dyadicLevel n k) (dyadicLevel n (k+1)),
        liveProduct (e ω) (U ω) (dyadicLevel n (k+1)) φ (fun _ => 1) ∂P.restrict A := by
  let D := fun k => τ ⁻¹' Set.Ico (dyadicLevel n k) (dyadicLevel n (k+1))
  have hd : ∀ k, NullMeasurableSet (D k) (P.restrict A) := fun _ =>
    (aemeasurable_stop_on e U τ hτ0 A hAτ hm hU hA).nullMeasurableSet_preimage measurableSet_Ico
  have hu : (⋃ k, D k) = Set.univ := by
    ext ω
    exact iff_of_true (Set.mem_iUnion.mpr ⟨_, (mem_dyadic_iff n _ (hτ0 ω)).mpr rfl⟩)
      (Set.mem_univ ω)
  have hj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω h1 h2
    exact hij (((mem_dyadic_iff n i (hτ0 ω)).mp h1).symm.trans
      ((mem_dyadic_iff n j (hτ0 ω)).mp h2))
  have hs := lintegral_iUnion₀ hd hj.aedisjoint
    (fun ω => liveProduct (e ω) (U ω) (upperLevel n (τ ω)) φ (fun _ => 1))
  rw [hu, Measure.restrict_univ] at hs
  refine hs.trans (tsum_congr fun k => setLIntegral_congr_fun₀ (hd k) ?_)
  intro ω hω
  dsimp only
  rw [upperLevel, (mem_dyadic_iff n k (hτ0 ω)).mp hω]

include hm he hU hi hτ0 hA hAτ in
theorem dyadic_integral_factor (hφ : Measurable φ) (n : ℕ) :
    ∫⁻ ω in A, liveProduct (e ω) (U ω) (upperLevel n (τ ω)) φ (fun _ => 1) ∂P =
    (∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P) *
      ∫⁻ ω in A, liveProduct (e ω) (U ω) (upperLevel n (τ ω)) (fun _ => 1) (fun _ => 1) ∂P := by
  rw [dyadic_integral_sum e U hm hU τ hτ0 A hA hAτ,
    dyadic_integral_sum e U hm hU τ hτ0 A hA hAτ, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  apply interval_branching e U τ hτ0 A hAτ hm he hU hi hA _ _ _ _ hφ
  · unfold dyadicLevel
    gcongr
    exact Nat.le_succ k
  · unfold dyadicLevel
    positivity

include hm hU in
theorem aemeasurable_liveProduct (hφ : Measurable φ)
    {cutoff : Ω → ℝ} (hcutoff : AEMeasurable cutoff (P.restrict A)) :
    AEMeasurable (fun ω => liveProduct (e ω) (U ω) (cutoff ω) φ (fun _ => 1)) (P.restrict A) := by
  have hp := (ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk hU.aemeasurable
  have hv : AEMeasurable (fun ω => e ω (U ω)) (P.restrict A) :=
    (continuous_eval.measurable.comp_aemeasurable hp).restrict
  have hs : NullMeasurableSet {ω | cutoff ω < e ω (U ω)} (P.restrict A) :=
    (hcutoff.prodMk hv).nullMeasurableSet_preimage (measurableSet_lt measurable_fst measurable_snd)
  have hz : AEMeasurable (fun ω => (e ω, U ω, cutoff ω)) (P.restrict A) :=
    hp.fst.restrict.prodMk (hU.aemeasurable.restrict.prodMk hcutoff)
  apply (((hφ.comp measurable_rationalChildProxy).comp_aemeasurable hz).indicator₀ hs).congr
  filter_upwards [ae_restrict_of_ae (ae_uniformTag_interior U hU)] with ω ht
  by_cases hl : cutoff ω < e ω (U ω)
  · simp [liveProduct, Set.indicator, hl, rationalChildProxy_eq_childCoordinates_of_active _ _ _ ht hl]
  · simp [liveProduct, Set.indicator, hl]

include hm hU hτ0 hA hAτ halive in
theorem tendsto_dyadic_integral (hφ : UnitTest φ) :
    Tendsto (fun n => ∫⁻ ω in A,
      liveProduct (e ω) (U ω) (upperLevel n (τ ω)) φ (fun _ => 1) ∂P) atTop
      (𝓝 (∫⁻ ω in A, φ (childPath (e ω) (U ω) (τ ω), childTag (e ω) (U ω) (τ ω)) ∂P)) := by
  have hτ := aemeasurable_stop_on e U τ hτ0 A hAτ hm hU hA
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun n => aemeasurable_liveProduct e U hm hU A hφ.meas
      ((measurable_upperLevel n).comp_aemeasurable hτ))
    (fun n => Eventually.of_forall fun ω => liveProduct_bound hφ unitTest_one _ _ _)
    (by simp) ?_
  filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (ae_uniformTag_interior U hU)] with ω hω ht
  have hl := halive ω hω
  have hd := tendsto_upperLevel (hτ0 ω)
  have hc := (tendsto_childPair_from_above (e ω) (U ω) (τ ω) ht hl).comp hd
  apply ((hφ.cont.tendsto _).comp hc).congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hd).1.eventually (gt_mem_nhds hl)] with n hn
  have hn' : upperLevel n (τ ω) < e ω (U ω) := hn
  simp [liveProduct, hn', Function.comp_def]

include hm he hU hi hτ0 hA hAτ halive in
theorem stopped_unit_test (hφ : UnitTest φ) :
    ∫⁻ ω in A, φ (childPath (e ω) (U ω) (τ ω), childTag (e ω) (U ω) (τ ω)) ∂P =
      P A * ∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P := by
  have hL := tendsto_dyadic_integral e U hm hU τ hτ0 A hA hAτ halive hφ
  have hR := tendsto_dyadic_integral e U hm hU τ hτ0 A hA hAτ halive unitTest_one
  have hf : (∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P) ≠ ∞ :=
    ne_of_lt ((lintegral_mono (g := fun _ => 1) (fun ω => hφ.bound _)).trans_lt (by simp))
  have ht := ((ENNReal.continuous_const_mul hf).tendsto _).comp hR
  have heq := tendsto_nhds_unique
    (hL.congr (dyadic_integral_factor e U hm he hU hi τ hτ0 A hA hAτ hφ.meas)) ht
  simpa [mul_comm] using heq

include hm hU hτ0 hA hAτ halive in
theorem aemeasurable_stopped_child :
    AEMeasurable (fun ω => (childPath (e ω) (U ω) (τ ω), childTag (e ω) (U ω) (τ ω)))
      (P.restrict A) := by
  have ht := aemeasurable_stop_on e U τ hτ0 A hAτ hm hU hA
  have hz : AEMeasurable (fun ω => (e ω, U ω, τ ω)) (P.restrict A) :=
    (ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk
      (hU.aemeasurable.restrict.prodMk ht)
  apply (measurable_rationalChildProxy.comp_aemeasurable hz).congr
  filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (ae_uniformTag_interior U hU)] with ω hω hu
  exact rationalChildProxy_eq_childCoordinates_of_active _ _ _ hu (halive ω hω)

include hm he hU hi hτ0 hA hAτ halive in
theorem stopped_child_law :
    (P.restrict A).map (fun ω => (childPath (e ω) (U ω) (τ ω),
      childTag (e ω) (U ω) (τ ω))) =
      P A • P.map (fun ω => ((e ω : I → ℝ), U ω)) := by
  have hX := aemeasurable_stopped_child e U hm hU τ hτ0 A hA hAτ halive
  have hY := aemeasurable_rawPathTag_of_uniformTag e U hm hU
  let ν := P.map (fun ω => ((e ω : I → ℝ), U ω))
  have : IsFiniteMeasure (P A • ν) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  apply child_law_ext
  intro f hf
  rw [lintegral_map' hf.meas.aemeasurable hX, lintegral_smul_measure,
    lintegral_map' hf.meas.aemeasurable hY]
  exact stopped_unit_test e U hm he hU hi τ hτ0 A hA hAτ halive hf

end

end LISPowerLaw.Proofs.TagBranching

end
