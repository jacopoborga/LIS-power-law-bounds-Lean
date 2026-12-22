module
public import LISPowerLaw.Proofs.TaggedJumps.TJ2
public import LISPowerLaw.Proofs.TaggedJumps.TJ1

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- One measurable index system represents both marked atoms and the unmarked path jumps. -/
theorem exists_indexed_marked_and_pathJumpMeasure :
    ∃ (J : (I → ℝ) × I → Set ℕ)
      (x : ℕ → (I → ℝ) × I → ℝ≥0 × Set.Ioi (0 : ℝ)),
      (∀ j, MeasurableSet {b | j ∈ J b}) ∧ (∀ j, Measurable (x j)) ∧
      (∀ (e : C(I, ℝ)) (s : ℕ → Sign) (t : I),
        Regularity.HasStrictDistinctInteriorLocalMinima e →
        (∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) → t ∈ Set.Ioo (0 : I) 1 →
        taggedMarkedJumpMeasure e s t =
          Measure.sum fun j : J (⇑e, t) =>
            Measure.dirac ((x j (⇑e, t)).1, (x j (⇑e, t)).2, s j)) ∧
      (∀ (e : C(I, ℝ)) (t : I),
        Regularity.HasStrictDistinctInteriorLocalMinima e →
        (∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) → t ∈ Set.Ioo (0 : I) 1 →
        (∀ u, taggedLampertiXi e t u ≠ ⊤) →
        Subordinator.pathJumpMeasure (fun u => (taggedLampertiXi e t u).toReal) =
          Measure.sum fun j : J (⇑e, t) => Measure.dirac (x j (⇑e, t))) := by
  obtain ⟨J, x, hJ, hx, hmarked⟩ := exists_indexed_taggedMarkedJumpMeasure
  refine ⟨J, x, hJ, hx, hmarked, ?_⟩
  intro e t hreg hpos ht hfin
  rw [← map_taggedMarkedJumpMeasure_eq_pathJumpMeasure e (fun _ => Sign.plus) t
    hreg hpos ht hfin]
  rw [hmarked e (fun _ => Sign.plus) t hreg hpos ht]
  rw [Measure.map_sum (show AEMeasurable
      (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => (z.1, z.2.1))
      (Measure.sum fun j : J (⇑e, t) => Measure.dirac
        ((x j (⇑e, t)).1, (x j (⇑e, t)).2, (fun _ => Sign.plus) j)) from
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable)]
  simp

end LISPowerLaw.Proofs.TaggedJumps

end
