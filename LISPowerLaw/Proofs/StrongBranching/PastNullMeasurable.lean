module

public import LISPowerLaw.Frozen.D101_branchingPast
public import Mathlib
public import LISPowerLaw.Proofs.Branching.Observations

/-! Events in a deterministic branching past are ambient null-measurable under the sample laws. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- Every event measurable in a deterministic branching past is null-measurable for the ambient
probability measure when the path, signs, and tags have their stated a.e. measurability. -/
theorem nullMeasurableSet_branchingPast
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (k : ℕ)
    (U : Fin k → Ω → I)
    (he : Measurable e)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ =>
      bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (h : ℝ) (hh : 0 ≤ h) (A : Set Ω)
    (hA : MeasurableSet[branchingPast e s U ⟨h, hh⟩] A) :
    NullMeasurableSet A P := by
  let X : Ω → LISPowerLaw.Proofs.Branching.Sample k :=
    fun ω => ((e ω, fun i => U i ω), s ω)
  have hX : AEMeasurable X P :=
    (he.aemeasurable.prodMk hU.aemeasurable).prodMk hs.aemeasurable
  let obs : Ω → LISPowerLaw.Proofs.Branching.Past k := fun ω =>
    LISPowerLaw.Proofs.Branching.past h (X ω)
  have hobs : AEMeasurable obs P :=
    LISPowerLaw.Proofs.Branching.meas_past h |>.aemeasurable.comp_aemeasurable hX
  have hEq : branchingPast e s U ⟨h, hh⟩ =
      MeasurableSpace.comap obs inferInstance := by
    unfold LISPowerLaw.branchingPast
    rfl
  have hA' : MeasurableSet[MeasurableSpace.comap obs inferInstance] A := by
    rw [← hEq]
    exact hA
  obtain ⟨B, hB, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  rw [← hpre]
  exact hobs.nullMeasurableSet_preimage hB

end LISPowerLaw.Proofs.StrongBranching

end
