module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.PoissonRM.All
public import LISPowerLaw.Proofs.PoissonTime.Subordinator
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureCore
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureSkeletonMeasure
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureBlocks

/-!
Transfer the jump measure law from the independent Poisson blocks via rational
skeletons. The cumulative jump sum is then itself a subordinator of the same law.
Compare the ordered paths by their Laplace transforms at rational times and
extend equality to all times by right continuity.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

set_option linter.style.haveILetI false in
/-- Transfer the path jump measure's PRM law from a reference subordinator whose jumps are
already identified with a Poisson random measure. -/
theorem pathJumpMeasure_isLaplacePRM_of_reference
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω' → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (hN : IsLaplacePRM N P' (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P')
    (hNY : ∀ᵐ ω ∂P', N ω = pathJumpMeasure (fun t => Y t ω)) :
    IsLaplacePRM (fun ω => pathJumpMeasure (fun t => X t ω)) P
        (lebesgueNNRealM.prod ν) ∧
      AEMeasurable (fun ω => pathJumpMeasure (fun t => X t ω)) P := by
  letI : IsProbabilityMeasure P := hX.1
  letI : IsProbabilityMeasure P' := hY.1
  have hXm : AEMeasurable (fun ω => pathJumpMeasure (fun t => X t ω)) P :=
    IsSubordinatorLM.aemeasurable_pathJumpMeasure hX
  have hLaw := IsSubordinatorLM.hasLaw_pathJumpMeasure_of_same_levy hX hY
  have hNYfun : (fun ω => N ω) =ᵐ[P']
      (fun ω => pathJumpMeasure (fun t => Y t ω)) := by
    filter_upwards [hNY] with ω hω
    exact hω
  have hlaw : P.map (fun ω => pathJumpMeasure (fun t => X t ω)) = P'.map N := by
    calc
      P.map (fun ω => pathJumpMeasure (fun t => X t ω)) =
          P'.map (fun ω => pathJumpMeasure (fun t => Y t ω)) := hLaw.2
      _ = P'.map N := Measure.map_congr hNYfun.symm
  exact ⟨LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.of_map_eq hN hNm hXm hlaw, hXm⟩

private theorem integrable_levy_defect {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))}
    [SigmaFinite ν] (hX : IsSubordinatorLM X P ν) :
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν := by
  simpa using (hX.2.2.2.2 1 1 zero_le_one).2.1

/-- The jump measure of a subordinator is a Poisson random measure with Lévy intensity. -/
theorem pathJumpMeasure_isLaplacePRM {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))}
    [SigmaFinite ν] (hX : IsSubordinatorLM X P ν) :
    IsLaplacePRM (fun ω => pathJumpMeasure fun u => X u ω) P (lebesgueNNRealM.prod ν) ∧
      AEMeasurable (fun ω => pathJumpMeasure fun u => X u ω) P := by
  obtain ⟨P', Y, hY, hN, hNY⟩ := exists_poisson_jump_reference (integrable_levy_defect hX)
  exact pathJumpMeasure_isLaplacePRM_of_reference hX hY hN
    LISPowerLaw.Proofs.PoissonRM.measurable_countablePoissonBlockN.aemeasurable hNY

/-- Ordered subordinators with the same Lévy measure agree simultaneously at every time. -/
theorem IsSubordinatorLM.ae_eq_of_le {X Y : ℝ≥0 → Ω → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P ν)
    (hle : ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ X t ω) :
    ∀ᵐ ω ∂P, (fun t => X t ω) = fun t => Y t ω := by
  apply IsSubordinatorLM.ae_eq_path_of_eq_rat_skeleton hX hY
  rw [ae_all_iff]
  intro q
  obtain ⟨hiX, _, heX⟩ := hX.2.2.2.2 q 1 zero_le_one
  obtain ⟨hiY, _, heY⟩ := hY.2.2.2.2 q 1 zero_le_one
  have horder : (fun ω => Real.exp (-1 * X q ω)) ≤ᵐ[P] fun ω => Real.exp (-1 * Y q ω) := by
    filter_upwards [hle] with ω hω
    simpa using hω q
  have he := (integral_eq_iff_of_ae_le hiX hiY horder).mp (heX.trans heY.symm)
  filter_upwards [he] with ω hω
  simpa using hω

/-- Almost every path is the cumulative sum of its jumps, simultaneously at all times. -/
theorem ae_eq_jumpSum {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ENNReal.ofReal (X t ω) =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ)
        ∂pathJumpMeasure fun u => X u ω := by
  obtain ⟨hN, hNm⟩ := pathJumpMeasure_isLaplacePRM hX
  obtain ⟨hfinite, hY⟩ :=
    LISPowerLaw.Proofs.PoissonTime.isSubordinatorLM_of_isLaplacePRM hN hNm
      (integrable_levy_defect hX)
  have heq := IsSubordinatorLM.ae_eq_of_le hX hY (by
    filter_upwards [IsSubordinatorLM.ae_jumpSum_le hX, hX.2.1] with ω hle hpath t
    have hpos : 0 ≤ X t ω := hpath.1 ▸ hpath.2.1 (show 0 ≤ t from bot_le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle t)).trans_eq
      (ENNReal.toReal_ofReal hpos))
  filter_upwards [heq, hfinite] with ω hω hf t
  rw [show X t ω = _ from congrFun hω t, ENNReal.ofReal_toReal (hf t)]

end LISPowerLaw.Proofs.Subordinator

end
