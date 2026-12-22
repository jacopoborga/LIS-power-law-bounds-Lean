module
public import LISPowerLaw.Proofs.Branching.ExtraData

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
/-- The hypotheses make the path, tag, and sign sequence mutually independent. -/
theorem taggedPathTag_indep_signs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → (I → ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he : Measurable e)
    (p : I)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw U (volume : Measure I) P)
    (hes : IndepFun e s P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) U P) :
    IndepFun (fun ω => (e ω, U ω)) s P := by
  let μe : Measure (I → ℝ) := P.map e
  have heLaw : HasLaw e μe P := ⟨he.aemeasurable, rfl⟩
  let μs : Measure (ℕ → Sign) := Measure.infinitePi fun _ : ℕ =>
    bernoulliMeasure Sign.plus Sign.minus p
  letI : IsProbabilityMeasure μe := heLaw.isProbabilityMeasure_iff.mp inferInstance
  letI : IsProbabilityMeasure μs := hs.isProbabilityMeasure_iff.mp inferInstance
  have hSU : IndepFun s U P := hU_ind.comp measurable_snd measurable_id
  have hUe_s : IndepFun (fun ω => (U ω, s ω)) e P :=
    LISPowerLaw.Proofs.Branching.indepFun_prod_left_of_indep_pair P U e s
      (volume : Measure I) μe μs hU heLaw hs hU_ind.symm hes
  have he_sU : IndepFun e (fun ω => (s ω, U ω)) P :=
    hUe_s.symm.comp measurable_id measurable_swap
  exact LISPowerLaw.Proofs.Branching.indepFun_prod_left_of_indep_pair P e s U
    μe μs (volume : Measure I) heLaw hs hU he_sU hSU

end LISPowerLaw.Proofs.TaggedJumps

end
