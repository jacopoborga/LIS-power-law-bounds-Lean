module

public import LISPowerLaw.Proofs.TaggedJumps.LampertiJump
public import LISPowerLaw.Proofs.Lamperti.Jump
public import LISPowerLaw.Proofs.Lamperti.XiOfConcat

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

open LISPowerLaw.Proofs.Lamperti

/-- A positive jump of a Lamperti transform comes from a strict drop of its source path at the
corresponding height. -/
theorem exists_strict_drop_of_lamperti_jump
    (F : ℝ → ℝ) (H : ℝ)
    (hF : IsLampertiPath F H)
    (u : ℝ≥0) (hu : 0 < u)
    (huFinite : xiOf F u ≠ ⊤)
    (hjump : Function.leftLim (fun v => (xiOf F v).toReal) u < (xiOf F u).toReal) :
    ∃ h : ℝ, ∃ hh : 0 < h, h < H ∧
      (clockOf F ⟨h, hh.le⟩).toNNReal = u ∧ F h < ⨅ l : Set.Iio h, F l := by
  let a : ℝ := sInf {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}
  have hclock := clockOf_eq_at_inverse hF u huFinite
  have haH : a < H := by
    have hcross := (xiOf_ne_top_iff hF u).mp huFinite
    obtain ⟨h, hh, hH, hcross⟩ := hcross
    have hle : a ≤ h := csInf_le ⟨0, fun _ hx => hx.choose⟩ ⟨hh, hcross⟩
    exact lt_of_le_of_lt hle hH
  have ha0 : 0 ≤ a := inverse_clock_nonneg hF u
  have hclock' : clockOf F ⟨a, ha0⟩ = u := by
    simpa [a] using hclock
  have haPos : 0 < a := by
    by_contra hnot
    have haEq : a = 0 := le_antisymm (le_of_not_gt hnot) ha0
    have hzero : clockOf F ⟨(0 : ℝ), le_rfl⟩ = 0 := by
      simp [clockOf]
    have hclockZero : clockOf F ⟨a, ha0⟩ = 0 := by
      simpa [haEq] using hzero
    rw [hclockZero] at hclock'
    have huZero : u = 0 := by
      exact_mod_cast hclock'.symm
    exact (ne_of_gt hu) huZero
  have htime : (clockOf F ⟨a, ha0⟩).toNNReal = u := by
    rw [hclock']
    rfl
  have hxiValue := xiOf_at_clock hF ha0 haH
  have hleft := xiOf_jump_leftLim hF a haPos haH
  have hjumpAtClock :
      Function.leftLim (fun v => (xiOf F v).toReal)
          (clockOf F ⟨a, haPos.le⟩).toNNReal <
        (xiOf F (clockOf F ⟨a, haPos.le⟩).toNNReal).toReal := by
    simpa only [htime] using hjump
  have hleft' :
      Function.leftLim (fun v => (xiOf F v).toReal)
          (clockOf F ⟨a, haPos.le⟩).toNNReal =
        -Real.log (⨅ l : Set.Iio a, F l) := by
    simpa only [show (⟨a, haPos.le⟩ : Set.Ici (0 : ℝ)) = ⟨a, ha0⟩ by
      congr 1] using hleft
  have hvalue' :
      (xiOf F (clockOf F ⟨a, haPos.le⟩).toNNReal).toReal = -Real.log (F a) := by
    rw [xiOf_at_clock hF haPos.le haH]
    simp
  have hlog : Real.log (F a) < Real.log (⨅ l : Set.Iio a, F l) := by
    rw [hleft', hvalue'] at hjumpAtClock
    exact neg_lt_neg_iff.mp hjumpAtClock
  have hleftPos : 0 < ⨅ l : Set.Iio a, F l := by
    have hne : (Set.Iio a).Nonempty := ⟨a - 1, by change a - 1 < a; linarith⟩
    have hbound : F a ≤ sInf (F '' Set.Iio a) :=
      le_csInf (hne.image F) (by
        rintro y ⟨l, hl, rfl⟩
        exact hF.antitone hl.le)
    have himage : F '' Set.Iio a = Set.range (fun l : Set.Iio a => F l) := by
      ext y
      simp
    change 0 < sInf (Set.range (fun l : Set.Iio a => F l))
    rw [← himage]
    exact lt_of_lt_of_le (hF.pos_of_lt ha0 haH) hbound
  have hFaPos : 0 < F a := hF.pos_of_lt ha0 haH
  have hdrop : F a < ⨅ l : Set.Iio a, F l := by
    exact (Real.log_lt_log_iff hFaPos hleftPos).mp hlog
  refine ⟨a, haPos, haH, ?_, hdrop⟩
  simpa only [taggedLampertiClock_eq_clockOf] using htime

end LISPowerLaw.Proofs.TaggedJumps

end
