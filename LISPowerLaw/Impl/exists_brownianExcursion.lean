module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Proofs.Brownian.BrownianExistence
public import LISPowerLaw.Proofs.Brownian.VervaatContinuous
public import LISPowerLaw.Proofs.Brownian.FirstArgminMeasurable

set_option linter.style.haveILetI false

/-! Provider of `LISPowerLaw.exists_brownianExcursion` (frozen in `LISPowerLaw/Frozen/T34_exists_brownianExcursion.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

/-!
Proof plan:
1. Construct a Brownian motion with continuous paths using the pre-Brownian construction, its
   fourth moment bound, and the Kolmogorov--Chentsov modification.
2. Show the bridge path is measurable as a map into `C(I, ℝ)` by checking evaluations, and show
   each coordinate of its Vervaat transform is measurable using measurable `firstArgmin` and
   joint evaluation.
3. On the almost-sure event `W 0 = 0`, the bridge has matching endpoints. Use the continuous
   Vervaat lemma there and the zero path elsewhere to obtain the required excursion law.
-/
theorem exists_brownianExcursion :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : Ω → C(I, ℝ)),
      IsProbabilityMeasure P ∧ (∀ t : I, Measurable fun ω => e ω t) ∧ IsBrownianExcursion e P := by
  obtain ⟨Ω, mΩ, P, W, hP, hWm, hWc, hW⟩ :=
    LISPowerLaw.Brownian.exists_isBrownianReal_continuous
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  let b : Ω → C(I, ℝ) := fun ω => bridgePath W hWc ω
  have hb : Measurable b := ContinuousMap.measurable_iff_eval.mpr fun t => by
    dsimp [b, bridgePath]
    exact (hWm (t : ℝ).toNNReal).sub ((measurable_const.mul (hWm 1)))
  let τ : Ω → I := fun ω => firstArgmin (b ω)
  have hτ : Measurable τ := LISPowerLaw.Brownian.measurable_firstArgmin.comp hb
  let v : Ω → I → ℝ := fun ω => vervaat (b ω)
  have hv : ∀ t : I, Measurable fun ω => v ω t := by
    intro t
    dsimp [v, vervaat]
    have ha : Measurable fun ω => Set.projIcc 0 1 zero_le_one
        (Int.fract ((τ ω : ℝ) + (t : ℝ))) := by
      exact continuous_projIcc.measurable.comp <|
        measurable_fract.comp <| (measurable_subtypeVal.comp hτ).add measurable_const
    have heval : Measurable fun ω => (b ω)
        (Set.projIcc 0 1 zero_le_one (Int.fract ((τ ω : ℝ) + (t : ℝ)))) := by
      exact continuous_eval.measurable.comp (hb.prodMk ha)
    have hmin : Measurable fun ω => (b ω) (τ ω) := by
      exact continuous_eval.measurable.comp (hb.prodMk hτ)
    exact heval.sub hmin
  let good : Set Ω := {ω | b ω 0 = b ω 1}
  have hgoodMeas : MeasurableSet good := by
    exact ((ContinuousMap.measurable_eval 0).comp hb).stronglyMeasurable.measurableSet_eq_fun
      ((ContinuousMap.measurable_eval 1).comp hb).stronglyMeasurable
  have hEqEndpoints (ω : Ω) : b ω 0 = b ω 1 ↔ W 0 ω = 0 := by
    simp [b, bridgePath]
  let e : Ω → C(I, ℝ) := fun ω =>
    if h : ω ∈ good then ⟨v ω, by
      apply LISPowerLaw.Brownian.continuous_vervaat
      simpa [good] using h
    ⟩ else 0
  have heval : ∀ t : I, Measurable fun ω => e ω t := by
    intro t
    have hcoord := hv t
    have hpoint : (fun ω => e ω t) = fun ω => if ω ∈ good then v ω t else 0 := by
      funext ω
      dsimp [e]
      split_ifs <;> rfl
    rw [hpoint]
    exact hcoord.ite hgoodMeas measurable_const
  have hzero : W 0 =ᵐ[P] fun _ => (0 : ℝ) := hW.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have haeGood : ∀ᵐ ω ∂P, ω ∈ good := by
    filter_upwards [hzero] with ω hω
    exact (hEqEndpoints ω).2 hω
  have hmap : (fun ω => ⇑(e ω)) =ᵐ[P] v := by
    filter_upwards [haeGood] with ω hω
    funext t
    simp [e, hω]
  have heMeas : Measurable fun ω => ⇑(e ω) :=
    Measurable.of_eval fun t => heval t
  have hvMeas : Measurable fun ω => v ω :=
    Measurable.of_eval fun t => hv t
  refine ⟨Ω, mΩ, P, e, hP, heval, ?_⟩
  refine ⟨Ω, inferInstance, P, W, hWc, hP, hP, hW, heMeas.aemeasurable,
    hvMeas.aemeasurable, ?_⟩
  exact Measure.map_congr hmap

end LISPowerLaw.Impl

end
