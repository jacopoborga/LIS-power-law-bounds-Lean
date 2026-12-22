module

public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- A monotone real-valued path has at most countably many positive jumps. -/
theorem countable_positive_pathJumps (x : ℝ≥0 → ℝ) (hx : Monotone x) :
    {s : ℝ≥0 | 0 < s ∧ Function.leftLim x s < x s}.Countable := by
  let J : Set ℝ≥0 := {s | 0 < s ∧ Function.leftLim x s < x s}
  let q : J → ℚ := fun s => Classical.choose (exists_rat_btwn s.2.2)
  have hqlo (s : J) : Function.leftLim x s.1 < (q s : ℝ) :=
    (Classical.choose_spec (exists_rat_btwn s.2.2)).1
  have hqhi (s : J) : (q s : ℝ) < x s.1 :=
    (Classical.choose_spec (exists_rat_btwn s.2.2)).2
  have hqin : Function.Injective q := by
    intro s t hst
    by_contra hne
    rcases lt_or_gt_of_ne hne with hstlt | htlt
    · have hq : (q s : ℝ) < (q t : ℝ) :=
        lt_trans (hqhi s) (lt_of_le_of_lt (hx.le_leftLim hstlt) (hqlo t))
      exact (ne_of_lt hq) (congrArg (fun r : ℚ => (r : ℝ)) hst)
    · have hq : (q t : ℝ) < (q s : ℝ) :=
        lt_trans (hqhi t) (lt_of_le_of_lt (hx.le_leftLim htlt) (hqlo s))
      exact (ne_of_lt hq) (congrArg (fun r : ℚ => (r : ℝ)) hst.symm)
  have hcount : (Set.univ : Set J).Countable :=
    Set.countable_of_injective_of_countable_image
      (Set.injOn_of_injective hqin) (Set.countable_univ.mono (by intro _ _; trivial))
  exact (Set.countable_univ_iff.mp hcount).to_set

end LISPowerLaw.Proofs.Subordinator

end
