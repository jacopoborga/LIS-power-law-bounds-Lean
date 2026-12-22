module

public import LISPowerLaw.Proofs.BridgeDecomp.FiniteStopping

/-! Preterminal bridge density on a first-hit grid cell. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- On a normalized preterminal path, the first-hit cell after relative time `r` and by the
terminal time. -/
def preterminalFirstHitCell (r : I) (y : ℝ) : Set C(I, ℝ) :=
  {f | r < fwdHit f y ∧ {t : I | f t ≤ -y}.Nonempty}

/-- The first-hit cell is exactly the event of no hit through `r` and a hit somewhere in the
preterminal interval. -/
theorem mem_preterminalFirstHitCell_iff {r : I} (hr : (r : ℝ) < 1) (y : ℝ)
    (f : C(I, ℝ)) :
    f ∈ preterminalFirstHitCell r y ↔
      (∀ t : I, t ≤ r → -y < f t) ∧ {t : I | f t ≤ -y}.Nonempty := by
  constructor
  · rintro ⟨hfirst, hHit⟩
    refine ⟨?_, hHit⟩
    intro t htr
    by_contra hnot
    have ht : f t ≤ -y := le_of_not_gt hnot
    have hle : fwdHit f y ≤ r := (fwdHit_le_of_mem ht).trans htr
    exact (not_le_of_gt hfirst) hle
  · rintro ⟨hno, hHit⟩
    refine ⟨?_, hHit⟩
    by_contra hnot
    have hle : fwdHit f y ≤ r := le_of_not_gt hnot
    obtain ⟨t, htr, ht⟩ := (fwdHit_le_iff_exists_of_lt_one hr).mp hle
    exact (not_le_of_gt (hno t htr)) ht

/-- The first-hit cell is measurable on continuous path space. -/
theorem measurableSet_preterminalFirstHitCell (r : I) (y : ℝ) :
    MeasurableSet (preterminalFirstHitCell r y) := by
  have hfirst : Measurable (fun f : C(I, ℝ) => fwdHit f y) := measurable_fwdHit y
  have hcompact : CompactSpace I := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact (Set.Icc (0 : ℝ) 1)
    exact isCompact_Icc
  have hclosed : IsClosed {q : C(I, ℝ) × I | q.1 q.2 ≤ -y} := by
    refine isClosed_le ?_ continuous_const
    exact continuous_eval.comp (continuous_fst.prodMk continuous_snd)
  have hproj := isClosedMap_fst_of_compactSpace
    (X := C(I, ℝ)) (Y := I) _ hclosed
  have hhit : MeasurableSet {f : C(I, ℝ) | {t : I | f t ≤ -y}.Nonempty} := by
    have heq : {f : C(I, ℝ) | {t : I | f t ≤ -y}.Nonempty} =
        Prod.fst '' {q : C(I, ℝ) × I | q.1 q.2 ≤ -y} := by
      ext f
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨(f, t), ht, rfl⟩
      · rintro ⟨q, hq, hqf⟩
        exact ⟨q.2, by simpa [hqf] using hq⟩
    rw [heq]
    exact hproj.measurableSet
  change MeasurableSet {f : C(I, ℝ) |
    r < fwdHit f y ∧ {t : I | f t ≤ -y}.Nonempty}
  exact (measurableSet_lt measurable_const hfirst).inter
    hhit
end LISPowerLaw.Proofs.BridgeDecomp

end
