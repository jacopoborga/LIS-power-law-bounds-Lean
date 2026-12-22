module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Proofs.Setup.CondIID
public import LISPowerLaw.Proofs.Setup.ExcursionProduct
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton
public import LISPowerLaw.Proofs.Setup.PermutonGate

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

set_option linter.style.haveILetI false

namespace LISPowerLaw.Setup

open LISPowerLaw

/-- Conditional assembly of the Brownian separable permuton setting. The regularity premise is
exactly the a.e. excursion regularity conclusion, for the excursion produced by the base data. -/
theorem exists_brownianSeparablePermuton_setup_of_aeRegular (p : I)
    (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : Ω → C(I, ℝ))
      (s : Ω → ℕ → Sign) (U : ℕ → Ω → I),
      IsProbabilityMeasure P ∧ (∀ t : I, Measurable fun ω => e ω t) ∧ IsBrownianExcursion e P ∧
      HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P ∧
      Measurable s ∧
      HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
      Measurable (fun ω i => U i ω) ∧
      IndepFun (fun ω t => e ω t) s P ∧
      IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P ∧
      IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P ∧
      ((∀ᵐ ω ∂P, ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
          ∃ m : I, q.1 < m ∧ m < q.2 ∧
            ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → e ω m < e ω u) →
        ∃ (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I),
          Measurable[_, borel (ProbabilityMeasure (I × I))] M ∧
          (∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω)) ∧
          (∀ᵐ ω ∂P, IsPermuton (sepPermuton (e ω) (s ω))) ∧
          (∀ i, Measurable (Z i)) ∧ IsCondIIDSample P M Z) := by
  obtain ⟨Ω, mΩ, P, e, s, U, hP, he, hBrown, hsLaw, hs, hULaw, hUseq, hIndES, hIndEU,
      hIndECU⟩ := exists_signedExcursionProduct p _hp0 _hp1
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  have heC : Measurable (e : Ω → C(I, ℝ)) := ContinuousMap.measurable_iff_eval.mpr he
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  have hX : Measurable X := heC.prodMk hs
  let G : (C(I, ℝ) × (ℕ → Sign)) → I → I × I :=
    fun y t => (t, excPsi (⇑y.1) y.2 t)
  have hG : Measurable (Function.uncurry G) := measurable_snd.prodMk measurable_excPsi_joint
  let M : Ω → ProbabilityMeasure (I × I) := fun ω => sepPermutonPM (X ω)
  have hM : Measurable[_, borel (ProbabilityMeasure (I × I))] M :=
    measurable_sepPermutonPM.comp hX
  have hM_eq : ∀ ω, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω) := by
    intro ω
    rfl
  have hMhat : ∀ y : C(I, ℝ) × (ℕ → Sign),
      (sepPermutonPM y : Measure (I × I)) = (volume : Measure I).map (G y) := by
    intro y
    rfl
  let Z : ℕ → Ω → I × I := fun i ω => G (X ω) (U i ω)
  have hZ : ∀ i, Measurable (Z i) := by
    intro i
    have hUi : Measurable (U i) :=
      (measurable_pi_apply i).comp hUseq
    exact hG.comp (hX.prodMk hUi)
  have hU : ∀ i, Measurable (U i) := fun i => (measurable_pi_apply i).comp hUseq
  have hcond : IsCondIIDSample P M Z := by
    exact condIID_core hX hU hULaw hIndECU hG measurable_sepPermutonPM hMhat
  refine ⟨Ω, mΩ, P, e, s, U, hP, he, hBrown, hsLaw, hs, hULaw, hUseq,
    hIndES, hIndEU, hIndECU, ?_⟩
  intro hregular
  refine ⟨M, Z, hM, ?_, ?_, hZ, hcond⟩
  · filter_upwards with ω
    exact hM_eq ω
  · filter_upwards [hregular] with ω hω
    exact isPermuton_sepPermuton_of_ae_regular (e ω) (s ω) hω

end LISPowerLaw.Setup

end
