module

public import LISPowerLaw.Proofs.Lemma25.TiltMeasure
public import LISPowerLaw.Proofs.Lemma25.TiltIndependent

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Under the Esscher tilt at time `t`, the probability that the state is at
most `x` is bounded by its density at the boundary `x`. -/
theorem finite_tilt_state_le_level
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (t : ℝ≥0) (x : ℝ) :
    finiteTiltMeasure P η a aStar t {ω | η t ω ≤ x} ≤
      ENNReal.ofReal (Real.exp (aStar * x - (t : ℝ) * a)) := by
  classical
  let d : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (aStar * η t ω - (t : ℝ) * a))
  have hηmeas := subordinator_time_aemeasurable P η ν hη t
  have hA : NullMeasurableSet {ω | η t ω ≤ x} P := by
    exact hηmeas.nullMeasurableSet_preimage
      (measurableSet_le measurable_id measurable_const)
  let A : Set Ω := {ω | η t ω ≤ x}
  have hAb : ∀ ω ∈ A, d ω ≤ ENNReal.ofReal
      (Real.exp (aStar * x - (t : ℝ) * a)) := by
    intro ω hω
    have hexp : Real.exp (aStar * η t ω - (t : ℝ) * a) ≤
        Real.exp (aStar * x - (t : ℝ) * a) := by
      apply Real.exp_le_exp.mpr
      exact sub_le_sub_right
        (mul_le_mul_of_nonneg_left hω haStar.le) _
    exact ENNReal.ofReal_le_ofReal hexp
  rw [show (finiteTiltMeasure P η a aStar t) A = P.withDensity d A by rfl]
  rw [MeasureTheory.withDensity_apply₀ d (by simpa [A] using hA)]
  calc
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (aStar * x - (t : ℝ) * a)) ∂P :=
          setLIntegral_mono measurable_const hAb
    _ = ENNReal.ofReal (Real.exp (aStar * x - (t : ℝ) * a)) * P A :=
          setLIntegral_const A _
    _ ≤ ENNReal.ofReal (Real.exp (aStar * x - (t : ℝ) * a)) := by
      have hPA : P A ≤ 1 := by
        calc
          P A ≤ P Set.univ := measure_mono (Set.subset_univ A)
          _ = 1 := hη.1.measure_univ
      calc
        _ ≤ ENNReal.ofReal (Real.exp (aStar * x - (t : ℝ) * a)) * 1 :=
          by gcongr
        _ = _ := by simp

end LISPowerLaw.Proofs.Lemma25

end
