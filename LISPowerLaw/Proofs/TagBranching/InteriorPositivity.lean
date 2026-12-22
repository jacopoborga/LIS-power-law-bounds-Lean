module

public import LISPowerLaw.Proofs.TagBranching.Definitions
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity

/-! Almost-sure positivity at the independent uniform tag, the base case for the `h ↓ 0` limit. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- A uniform tag lies in the open unit interval and sees a positive excursion height almost
surely. -/
theorem ae_tag_interior_and_positive {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : I) 1 ∧ 0 < e ω (U ω) := by
  have hvolume : ∀ᵐ t ∂(volume : Measure I), t ∈ Set.Ioo (0 : I) 1 := by
    have hp : Measurable (fun t : I => t ∈ Set.Ioo (0 : I) 1) :=
      measurableSet_setOfPred.mp measurableSet_Ioo
    rw [ae_iff_prob_eq_one hp]
    change (volume : Measure I) (Set.Ioo (0 : I) 1) = 1
    simp
  have htag : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : I) 1 :=
    ae_of_ae_map hU.aemeasurable (by rw [hU.map_eq]; exact hvolume)
  have hpos := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  filter_upwards [htag, hpos] with ω hωtag hωpos
  exact ⟨hωtag, hωpos (U ω) hωtag.1 hωtag.2⟩

end LISPowerLaw.Proofs.TagBranching

end
