module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Proofs.Setup.JointMinBetween
public import LISPowerLaw.Proofs.Setup.BorelProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal ENNReal

namespace LISPowerLaw.Setup

open LISPowerLaw

private theorem measurableSet_excPrec_joint :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
      ExcPrec (⇑q.1.1) q.1.2 q.2.1 q.2.2} := by
  have hplus := LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.plus
  have hminus := LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.minus
  have hswap := hminus.preimage
    (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => (q.1, q.2.swap) by fun_prop)
  change MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
    MinBetween (⇑q.1.1) q.1.2 q.2.1 q.2.2 Sign.plus ∨
      MinBetween (⇑q.1.1) q.1.2 q.2.2 q.2.1 Sign.minus}
  exact hplus.union hswap

theorem measurable_excPsi_joint :
    Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I => excPsi (⇑z.1.1) z.1.2 z.2 := by
  have hset : MeasurableSet {z : ((C(I, ℝ) × (ℕ → Sign)) × I) × I |
      ExcPrec (⇑z.1.1.1) z.1.1.2 z.2 z.1.2} := by
    exact measurableSet_excPrec_joint.preimage
      (show Measurable fun z : ((C(I, ℝ) × (ℕ → Sign)) × I) × I =>
        (z.1.1, (z.2, z.1.2)) by fun_prop)
  have hvol : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I =>
      volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2} :=
    measurable_measure_prodMk_left hset
  have hreal : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I =>
      (volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2}).toReal := hvol.ennreal_toReal
  have hbound : ∀ z : (C(I, ℝ) × (ℕ → Sign)) × I,
      0 ≤ (volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2}).toReal ∧
        (volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2}).toReal ≤ 1 := by
    intro z
    constructor
    · exact ENNReal.toReal_nonneg
    · have hm : volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2} ≤ 1 := prob_le_one
      calc
        (volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2}).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top hm
        _ = 1 := ENNReal.toReal_one
  have hmk : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I =>
      (⟨(volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2}).toReal, hbound z⟩ : I) :=
    hreal.subtype_mk (h := hbound)
  have heq : (fun z : (C(I, ℝ) × (ℕ → Sign)) × I => excPsi (⇑z.1.1) z.1.2 z.2) =
      fun z => ⟨(volume {x : I | ExcPrec (⇑z.1.1) z.1.2 x z.2}).toReal, hbound z⟩ := by
    funext z
    rfl
  rw [heq]
  exact hmk

noncomputable def sepPermutonPM (y : C(I, ℝ) × (ℕ → Sign)) : ProbabilityMeasure (I × I) :=
  ⟨sepPermuton (⇑y.1) y.2, by
    change IsProbabilityMeasure ((volume : Measure I).map fun t => (t, excPsi (⇑y.1) y.2 t))
    infer_instance⟩

theorem measurable_sepPermutonPM :
    Measurable[_, borel (ProbabilityMeasure (I × I))] sepPermutonPM := by
  have hG : Measurable fun z : (C(I, ℝ) × (ℕ → Sign)) × I => (z.2, excPsi (⇑z.1.1) z.1.2 z.2) :=
    measurable_snd.prodMk measurable_excPsi_joint
  have hmeasure : Measurable fun y : C(I, ℝ) × (ℕ → Sign) => sepPermuton (⇑y.1) y.2 := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hsect : Measurable fun y : C(I, ℝ) × (ℕ → Sign) =>
        volume {t : I | (t, excPsi (⇑y.1) y.2 t) ∈ A} := by
      have hpre : MeasurableSet {z : (C(I, ℝ) × (ℕ → Sign)) × I |
          (z.2, excPsi (⇑z.1.1) z.1.2 z.2) ∈ A} := hG hA
      exact measurable_measure_prodMk_left hpre
    have hEq : (fun y : C(I, ℝ) × (ℕ → Sign) => (sepPermuton (⇑y.1) y.2) A) =
        fun y : C(I, ℝ) × (ℕ → Sign) =>
          (volume : Measure I) ({t : I | (t, excPsi (⇑y.1) y.2 t) ∈ A} : Set I) := by
      funext y
      change ((volume : Measure I).map (fun t : I => (t, excPsi (⇑y.1) y.2 t))) A = _
      exact Measure.map_apply (hG.comp (measurable_prodMk_left (x := y))) hA
    rw [hEq]
    exact hsect
  have hPM : Measurable sepPermutonPM := by
    change Measurable fun y : C(I, ℝ) × (ℕ → Sign) =>
      (⟨sepPermuton (⇑y.1) y.2,
        by change IsProbabilityMeasure ((volume : Measure I).map fun t =>
          (t, excPsi (⇑y.1) y.2 t)); infer_instance⟩ : ProbabilityMeasure (I × I))
    exact hmeasure.subtype_mk
  exact LISPowerLaw.Setup.gate_measurable_borel_probabilityMeasure hPM

end LISPowerLaw.Setup

end
