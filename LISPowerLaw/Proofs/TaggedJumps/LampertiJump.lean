module

public import LISPowerLaw.Frozen.D87_taggedLampertiClock
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.Lamperti.Jump

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

open LISPowerLaw.Proofs.Lamperti

/-- The frozen tagged clock is the landed Lamperti clock of the tagged fragment length. -/
theorem taggedLampertiClock_eq_clockOf (e : C(I, ℝ)) (t : I)
    (h : Set.Ici (0 : ℝ)) :
    taggedLampertiClock e t h =
      Lamperti.clockOf (fun r => taggedFragmentLength e t r) h := rfl

/-- The frozen tagged Lamperti path is the landed Lamperti transform of the tagged fragment
length. -/
theorem taggedLampertiXi_eq_xiOf (e : C(I, ℝ)) (t : I) (u : ℝ≥0) :
    taggedLampertiXi e t u =
      Lamperti.xiOf (fun r => taggedFragmentLength e t r) u := rfl

/-- At the clock time of an alive height, `taggedLampertiXi` has the jump value and left limit
given by the Lamperti jump formula. -/
theorem taggedLampertiXi_jump_at_clock
    (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (hh : 0 < h) (hH : h < e t) :
    taggedLampertiXi e t (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal =
        ((-Real.log (taggedFragmentLength e t h) : ℝ) : EReal) ∧
      Function.leftLim (fun u => (taggedLampertiXi e t u).toReal)
          (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal =
        -Real.log (⨅ l : Set.Iio h, taggedFragmentLength e t l) := by
  have hj := Lamperti.xiOf_jump hF h hh hH
  rw [taggedLampertiXi_eq_xiOf, taggedLampertiClock_eq_clockOf]
  exact hj

/-- The jump size at an alive height is the logarithmic drop in the tagged fragment length. -/
theorem taggedLampertiXi_jumpSize_at_clock
    (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (hh : 0 < h) (hH : h < e t)
    (hjump : taggedFragmentLength e t h <
      ⨅ l : Set.Iio h, taggedFragmentLength e t l) :
    (taggedLampertiXi e t (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal).toReal -
        Function.leftLim (fun u => (taggedLampertiXi e t u).toReal)
          (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal =
      Real.log (⨅ l : Set.Iio h, taggedFragmentLength e t l) -
        Real.log (taggedFragmentLength e t h) ∧
    0 < Real.log (⨅ l : Set.Iio h, taggedFragmentLength e t l) -
      Real.log (taggedFragmentLength e t h) := by
  obtain ⟨hvalue, hleft⟩ :=
    taggedLampertiXi_jump_at_clock e t h hF hh hH
  have hFpos : 0 < taggedFragmentLength e t h :=
    hF.pos_of_lt hh.le hH
  have hvalueReal :
      (taggedLampertiXi e t (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal).toReal =
        -Real.log (taggedFragmentLength e t h) := by
    rw [hvalue]
    simp
  constructor
  · rw [hvalueReal, hleft]
    ring
  · exact sub_pos.mpr (Real.log_lt_log hFpos hjump)

end LISPowerLaw.Proofs.TaggedJumps

end
