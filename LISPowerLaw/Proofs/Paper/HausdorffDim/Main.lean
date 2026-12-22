module

public import LISPowerLaw.Proofs.Paper.HausdorffDim.Bridge
public import LISPowerLaw.Proofs.Paper.HausdorffDim.Transfer
public import LISPowerLaw.Proofs.BridgeDecomp.RandomShift

/-! Lemma 2.1(e). The dimension of the nonregular times of a Brownian excursion. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open Regularity BridgeDecomp ExcursionRegularity

/-- On the bridge law, approach the critical exponent from both sides. -/
theorem ae_dimH_vervaat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hc : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ f : C(I, ℝ) ∂P.map (bridgePath W hc),
      Continuous (vervaat f) ∧ dimH (exceptional (vervaat f)) = 1 / 2 := by
  let μ := P.map (bridgePath W hc)
  have hm := aemeasurable_bridgePath hW hc
  have hend : ∀ᵐ f : C(I, ℝ) ∂μ, f 0 = f 1 :=
    (ae_map_iff hm (measurableSet_eq_fun (continuous_eval_const 0).measurable
      (continuous_eval_const 1).measurable)).mpr (ae_bridgePath_endpoints_eq hW hc)
  have hp : ∀ᵐ f : C(I, ℝ) ∂μ, 0 < vervaat f unitInterval.half := by
    have hmeas : Measurable fun f : C(I, ℝ) => vervaat f unitInterval.half :=
      (measurable_pi_apply _).comp measurable_vervaat_raw
    apply (ae_map_iff hm (measurableSet_lt measurable_const hmeas)).mpr
    filter_upwards [ae_vervaat_brownianBridge_pos_interior hW hc] with ω hω
    exact hω _ (by norm_num) (by norm_num)
  obtain ⟨r, -, hr, hlim⟩ := exists_seq_strictMono_tendsto' (by norm_num : (0 : ℝ≥0) < 1/2)
  have hseq : ∀ᵐ f : C(I, ℝ) ∂μ, ∀ n : ℕ,
      dimH (exceptional f) ≤ ENNReal.ofNNReal (1 - r n) ∧ ∃ C, HolderWith C (r n) f :=
    ae_all_iff.mpr fun n => ae_bridge_estimate hW hc (hr n).1 (by exact_mod_cast (hr n).2)
  have he : ENNReal.ofNNReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  have hlow : Tendsto (fun n => ENNReal.ofNNReal (r n)) atTop (𝓝 (1/2)) := by
    rw [← he]
    exact (ENNReal.continuous_coe.tendsto _).comp hlim
  have hupp : Tendsto (fun n => ENNReal.ofNNReal (1 - r n)) atTop (𝓝 (1/2)) := by
    have hsub : (1 : ℝ≥0) - 1/2 = 1/2 := by
      apply NNReal.eq
      rw [NNReal.coe_sub (by norm_num)]
      norm_num
    rw [← he, ← hsub]
    exact (ENNReal.continuous_coe.tendsto _).comp (tendsto_const_nhds.sub hlim)
  filter_upwards [hend,hp,hseq] with f hf hpos hd
  have hv := LISPowerLaw.Brownian.continuous_vervaat f hf
  have hb : vervaat f 0 < vervaat f unitInterval.half := by
    rwa [vervaat_zero_of_endpoints_eq hf]
  refine ⟨hv, le_antisymm (ge_of_tendsto hupp ?_) (le_of_tendsto hlow ?_)⟩
  · exact Eventually.of_forall fun n => (dimH_vervaat_le f).trans (hd n).1
  · apply Eventually.of_forall
    intro n
    obtain ⟨C,hC⟩ := (hd n).2
    exact le_dimH_vervaat (hr n).1 hC hv hb

/-- Recover a continuous path from its coordinates by measurable factorization. -/
theorem exists_decoder :
    ∃ D : (I → ℝ) → C(I, ℝ), Measurable D ∧ ∀ f : C(I, ℝ), D f = f := by
  let c : C(I, ℝ) → I → ℝ := fun f => f
  have hm : Measurable[MeasurableSpace.comap c inferInstance] (id : C(I, ℝ) → C(I, ℝ)) := by
    have he : MeasurableSpace.comap c inferInstance = (inferInstance : MeasurableSpace C(I, ℝ)) := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp [MeasurableSpace.pi, c, MeasurableSpace.comap_iSup, Function.comp_def]
    rw [he]
    exact measurable_id
  obtain ⟨D,hD,h⟩ := hm.exists_eq_measurable_comp
  exact ⟨D,hD,fun f => (congrFun h f).symm⟩

/-- Lemma 2.1(e), L705. The complement is taken in the closed unit interval. -/
theorem lem2_1_e_hausdorff_dimension
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, dimH {t : I | ¬ IsRegularPoint (e ω) t} = 1 / 2 := by
  obtain ⟨Ω',m',P',W,hc,_,hP',hW,heRaw,_,hlaw⟩ := he
  obtain ⟨D,hD,hdec⟩ := exists_decoder
  let μ := P'.map (bridgePath W hc)
  let F := D ∘ vervaat
  have hF : Measurable F := hD.comp measurable_vervaat_raw
  have hB := aemeasurable_bridgePath hW hc
  have heM : Measurable e := ContinuousMap.measurable_iff_eval.mpr he_meas
  have heq : P.map e = μ.map F := by
    have heq₁ : (P.map (fun ω => ⇑(e ω))).map D = P.map e := by
      rw [hD.aemeasurable.map_map_of_aemeasurable heRaw]
      exact congrArg (fun g : Ω → C(I, ℝ) => P.map g) (funext fun ω => hdec (e ω))
    rw [← heq₁, hlaw]
    have heq₂ : P'.map (fun ω => vervaat (bridgePath W hc ω)) = μ.map vervaat :=
      (measurable_vervaat_raw.aemeasurable.map_map_of_aemeasurable hB).symm
    rw [heq₂, Measure.map_map hD measurable_vervaat_raw]
  have h : ∀ᵐ g : C(I, ℝ) ∂P.map e, dimH (exceptional g) = 1/2 := by
    rw [heq]
    apply ae_map_path hF
    filter_upwards [ae_dimH_vervaat hW hc] with f hf
    have hval : F f = (⟨vervaat f, hf.1⟩ : C(I, ℝ)) := hdec ⟨vervaat f, hf.1⟩
    rw [hval]
    exact hf.2
  exact ae_of_ae_map heM.aemeasurable h

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
