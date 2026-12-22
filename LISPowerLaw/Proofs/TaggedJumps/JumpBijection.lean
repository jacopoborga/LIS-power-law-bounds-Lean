module

public import LISPowerLaw.Proofs.TaggedJumps.JumpSurjectivity
public import LISPowerLaw.Proofs.TaggedJumps.JumpMeasureReindex

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

open LISPowerLaw.Proofs.Lamperti

/-- The tagged source atoms and positive Lamperti jumps are in bijection on a regular path. -/
noncomputable def taggedSourcePathJumpEquiv
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u)
    (hF : IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤) :
    {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} ≃
    {u : ℝ≥0 // 0 < u ∧
      Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u <
        (taggedLampertiXi e t u).toReal} := by
  let f := taggedSourceToPathJump e s t hF
  have hinj : Function.Injective f := taggedSourceToPathJump_injective e s t hreg hF
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨x, _, hAtom⟩ := exists_taggedSourceAtom_for_pathJump
      e s t hreg hpos hF hfin j
    have hselected := taggedSourceToPathJump_spec e s t hF x
    have hpaths :
        Subordinator.pathJumpAtom (fun v => (taggedLampertiXi e t v).toReal) (f x) =
          Subordinator.pathJumpAtom (fun v => (taggedLampertiXi e t v).toReal) j :=
      hselected.symm.trans hAtom
    have hfj : f x = j :=
      Subordinator.pathJumpAtom_injective _ hpaths
    exact ⟨x, hfj⟩
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

/-- The unsigned image of the tagged marked measure is the path jump measure whenever the
Lamperti path is regular and finite at every clock time. -/
theorem map_taggedMarkedJumpMeasure_eq_pathJumpMeasure_of_IsLampertiPath
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u)
    (hF : IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤) :
    (taggedMarkedJumpMeasure e s t).map (fun z => (z.1, z.2.1)) =
      Subordinator.pathJumpMeasure (fun u => (taggedLampertiXi e t u).toReal) := by
  apply map_taggedMarkedJumpMeasure_eq_pathJumpMeasure_of_equiv e s t
    (taggedSourcePathJumpEquiv e s t hreg hpos hF hfin)
  intro x
  exact taggedSourceToPathJump_spec e s t hF x

end LISPowerLaw.Proofs.TaggedJumps

end
