module

public import LISPowerLaw.Proofs.Lemma25.FirstPassageTilt
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureCore

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- A strict overshoot at first passage is represented by the corresponding
atom of the path jump measure. -/
theorem firstPassage_overshoot_is_jump_measure_atom
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω) (x y : ℝ)
    (hx : 0 < x) (hy : 0 ≤ y) (hzero : η 0 ω = 0)
    (hmono : Monotone (fun t : ℝ≥0 => η t ω))
    (hne : LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤)
    (hover : x + y < η
      (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω) :
    ∃ j : {s : ℝ≥0 // 0 < s ∧
        Function.leftLim (fun t : ℝ≥0 => η t ω) s < η s ω},
      j.1 = (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ∧
        x + y - Function.leftLim (fun t : ℝ≥0 => η t ω)
            (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal <
          (LISPowerLaw.Proofs.Subordinator.pathJumpAtom
          (fun t => η t ω) j).2.1 := by
  obtain ⟨hpositive, hjump, hthreshold⟩ :=
    firstPassage_overshoot_forces_positive_jump η ω x y hx hy hzero hmono hne hover
  refine ⟨⟨(LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal,
    ⟨hpositive, hjump⟩⟩, rfl, ?_⟩
  change x + y - Function.leftLim (fun t : ℝ≥0 => η t ω)
      (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal <
    η (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω -
    Function.leftLim (fun t : ℝ≥0 => η t ω)
      (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal
  exact hthreshold
end LISPowerLaw.Proofs.Lemma25

end
