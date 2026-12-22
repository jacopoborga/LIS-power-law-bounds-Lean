module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Proofs.Setup.JointMinBetween

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Setup

open LISPowerLaw

theorem measurableSet_isRegularPoint_joint :
    MeasurableSet {p : C(I, ℝ) × I | IsRegularPoint p.1 p.2} := by
  have hrepr : {p : C(I, ℝ) × I | IsRegularPoint p.1 p.2} =
      ⋂ n : ℕ,
        (⋃ t₁ : I, {p : C(I, ℝ) × I | (p.2 : ℝ) - 1 / ((n : ℝ) + 1) < t₁ ∧
          t₁ < p.2 ∧ p.1 t₁ < p.1 p.2}) ∩
        (⋃ t₂ : I, {p : C(I, ℝ) × I | p.2 < t₂ ∧
          (t₂ : ℝ) < (p.2 : ℝ) + 1 / ((n : ℝ) + 1) ∧ p.1 t₂ < p.1 p.2}) := by
    ext p
    simp only [IsRegularPoint, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_iUnion]
    constructor
    · intro hp n
      exact hp _ (by positivity)
    · intro hp ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨⟨t₁, h₁, h₂, h₃⟩, ⟨t₂, h₄, h₅, h₆⟩⟩ := hp n
      exact ⟨⟨t₁, by linarith, h₂, h₃⟩, ⟨t₂, h₄, by linarith, h₆⟩⟩
  rw [hrepr]
  refine MeasurableSet.iInter fun n => (IsOpen.measurableSet ?_).inter (IsOpen.measurableSet ?_)
  · refine isOpen_iUnion fun t₁ => ?_
    have hleft : IsOpen {p : C(I, ℝ) × I | (p.2 : ℝ) - 1 / ((n : ℝ) + 1) < t₁} :=
      isOpen_lt (continuous_subtypeVal.comp continuous_snd |>.sub continuous_const) continuous_const
    have hmid : IsOpen {p : C(I, ℝ) × I | t₁ < p.2} :=
      isOpen_lt continuous_const continuous_snd
    have hval : IsOpen {p : C(I, ℝ) × I | p.1 t₁ < p.1 p.2} :=
      isOpen_lt (continuous_eval.comp (continuous_fst.prodMk continuous_const))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
    simpa only [Set.ofPred_and, Set.inter_assoc] using (hleft.inter hmid).inter hval
  · refine isOpen_iUnion fun t₂ => ?_
    have hleft : IsOpen {p : C(I, ℝ) × I | p.2 < t₂} :=
      isOpen_lt continuous_snd continuous_const
    have hmid : IsOpen {p : C(I, ℝ) × I | (t₂ : ℝ) < (p.2 : ℝ) + 1 / ((n : ℝ) + 1)} :=
      isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd |>.add continuous_const)
    have hval : IsOpen {p : C(I, ℝ) × I | p.1 t₂ < p.1 p.2} :=
      isOpen_lt (continuous_eval.comp (continuous_fst.prodMk continuous_const))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
    simpa only [Set.ofPred_and, Set.inter_assoc] using (hleft.inter hmid).inter hval

theorem measurableSet_cographonRel_joint :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
      cographonRel q.1.1 q.1.2 q.2.1 q.2.2} := by
  have hreg₁ := measurableSet_isRegularPoint_joint.preimage
    (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => (q.1.1, q.2.1) by fun_prop)
  have hreg₂ := measurableSet_isRegularPoint_joint.preimage
    (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => (q.1.1, q.2.2) by fun_prop)
  have hmin₁ := LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.minus
  have hmin₂ := hmin₁.preimage
    (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => (q.1, q.2.swap) by fun_prop)
  change MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
    ¬ (IsRegularPoint q.1.1 q.2.1 ∧ IsRegularPoint q.1.1 q.2.2 ∧
      (MinBetween (⇑q.1.1) q.1.2 q.2.1 q.2.2 Sign.minus ∨
        MinBetween (⇑q.1.1) q.1.2 q.2.2 q.2.1 Sign.minus))}
  exact (hreg₁.inter (hreg₂.inter (hmin₁.union hmin₂))).compl

private theorem measurableSet_cographon_condition {k : ℕ} (F : SimpleGraph (Fin k)) :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin k → I) |
      ∀ i j, F.Adj i j → cographonRel q.1.1 q.1.2 (q.2 i) (q.2 j)} := by
  classical
  have heq : {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin k → I) |
      ∀ i j, F.Adj i j → cographonRel q.1.1 q.1.2 (q.2 i) (q.2 j)} =
      ⋂ i : Fin k, ⋂ j : Fin k, {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin k → I) |
        F.Adj i j → cographonRel q.1.1 q.1.2 (q.2 i) (q.2 j)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : F.Adj i j
  · have hmap : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (Fin k → I) =>
        (q.1, (q.2 i, q.2 j)) := by fun_prop
    simpa [hij] using (measurableSet_cographonRel_joint.preimage hmap)
  · simp [hij]

theorem measurable_cographon :
    Measurable (fun y : C(I, ℝ) × (ℕ → Sign) => cographon y.1 y.2) := by
  rw [measurable_iff_comap_le]
  rw [LISPowerLaw.instMeasurableSpaceGraphon01, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro k
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro F
  rw [MeasurableSpace.comap_comp]
  have hjoint := measurableSet_cographon_condition F
  have hsection : Measurable fun y : C(I, ℝ) × (ℕ → Sign) =>
      volume {x : Fin k → I | ∀ i j, F.Adj i j → cographonRel y.1 y.2 (x i) (x j)} :=
    measurable_measure_prodMk_left hjoint
  apply Measurable.comap_le
  have heq : (fun y : C(I, ℝ) × (ℕ → Sign) => homDensity F (cographon y.1 y.2)) =
      fun y => volume {x : Fin k → I | ∀ i j, F.Adj i j →
        cographonRel y.1 y.2 (x i) (x j)} := by
    funext y
    rfl
  change Measurable (fun y : C(I, ℝ) × (ℕ → Sign) => homDensity F (cographon y.1 y.2))
  rw [heq]
  exact hsection

end LISPowerLaw.Setup

end
