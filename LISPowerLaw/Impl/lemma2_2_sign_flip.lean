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
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D37_lambdaLower
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Proofs.Assembly.SignFlip

/-! Provider of `LISPowerLaw.Gates.lemma2_2_sign_flip` (frozen in `LISPowerLaw/Frozen/T56_lemma2_2_sign_flip.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

theorem lemma2_2_sign_flip (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    let s' : Ω → ℕ → Sign := fun ω j =>
      match s ω j with
      | .plus => Sign.minus
      | .minus => Sign.plus
    HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus
      (⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩ : I)) P ∧
    IndepFun (fun ω t => e ω t) s' P ∧
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s' ω)) (fun ω i => U i ω) P := by
  let q : I := ⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩
  let s' : Ω → ℕ → Sign := fun ω j =>
    match s ω j with
    | .plus => Sign.minus
    | .minus => Sign.plus
  have hq : q = unitInterval.symm p := by
    ext
    simp [q, unitInterval.symm]
  have hprod :
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p).map
          LISPowerLaw.Proofs.Assembly.flipSigns =
        Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus q := by
    change (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p).map
      (fun x j => LISPowerLaw.Proofs.Assembly.flipSign (x j)) = _
    rw [Measure.infinitePi_map_pi
      (μ := fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p)
      (f := fun _ => LISPowerLaw.Proofs.Assembly.flipSign)
      (fun _ => LISPowerLaw.Proofs.Assembly.measurable_flipSign)]
    congr 1
    funext i
    exact LISPowerLaw.Proofs.Assembly.bernoulli_flip p q hq
  have hs' : HasLaw (fun ω => LISPowerLaw.Proofs.Assembly.flipSigns (s ω))
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus q) P := by
    refine ⟨LISPowerLaw.Proofs.Assembly.measurable_flipSigns.comp_aemeasurable hs.aemeasurable, ?_⟩
    calc
      P.map (fun ω => LISPowerLaw.Proofs.Assembly.flipSigns (s ω)) =
          (P.map s).map LISPowerLaw.Proofs.Assembly.flipSigns := by
        exact (AEMeasurable.map_map_of_aemeasurable
          (μ := P) (f := s) (g := LISPowerLaw.Proofs.Assembly.flipSigns)
          LISPowerLaw.Proofs.Assembly.measurable_flipSigns.aemeasurable
          hs.aemeasurable).symm
      _ = (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p).map
            LISPowerLaw.Proofs.Assembly.flipSigns := by rw [hs.map_eq]
      _ = Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus q := hprod
  have hes' :
      IndepFun (fun ω t => e ω t) (fun ω => LISPowerLaw.Proofs.Assembly.flipSigns (s ω)) P := by
    convert (IndepFun.comp hes measurable_id
      LISPowerLaw.Proofs.Assembly.measurable_flipSigns) using 1 <;> rfl
  have hU_ind' :
      IndepFun
        (fun ω => ((fun t => e ω t : I → ℝ), LISPowerLaw.Proofs.Assembly.flipSigns (s ω)))
        (fun ω i => U i ω) P := by
    convert (IndepFun.comp hU_ind
        (measurable_fst.prodMk
          (LISPowerLaw.Proofs.Assembly.measurable_flipSigns.comp measurable_snd))
        measurable_id) using 1 <;> rfl
  refine ⟨?_, hes', hU_ind'⟩
  change HasLaw (fun ω => LISPowerLaw.Proofs.Assembly.flipSigns (s ω))
    (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus q) P
  exact hs'

end LISPowerLaw.Impl

end
