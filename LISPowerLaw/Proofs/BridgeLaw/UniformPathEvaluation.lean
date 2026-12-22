module

public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion

/-! Independent uniform sampling from a random continuous path is evaluation under the product
of the path law and uniform measure. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw
/-- The frozen first minimizer attains the minimum of the path. -/
theorem firstArgmin_spec (f : C(I, ℝ)) (t : I) :
    f (firstArgmin f) ≤ f t := by
  let S : Set I := {s | ∀ u : I, f s ≤ f u}
  have hclosed : IsClosed S := by
    rw [show S = ⋂ u : I, {s : I | f s ≤ f u} by ext s; simp [S]]
    exact isClosed_iInter fun u => isClosed_le f.continuous continuous_const
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set I).Nonempty) f.continuous.continuousOn
  have hne : S.Nonempty := ⟨m, fun u => hm (Set.mem_univ u)⟩
  have hs : sInf S ∈ S := hclosed.csInf_mem hne (OrderBot.bddBelow _) 
  exact hs t
/-- Coordinate-process independence from a uniform time implies independence of the
continuous-path-valued excursion from that time. -/
theorem indepFun_excursionPath_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (hInd : IndepFun (fun ω t => e ω t) U P) : IndepFun e U P := by
  rw [IndepFun_iff_Indep] at hInd ⊢
  apply indep_of_indep_of_le_left hInd
  change MeasurableSpace.comap e (inferInstance : MeasurableSpace C(I, ℝ)) ≤
    MeasurableSpace.comap (fun ω t => e ω t) (inferInstance : MeasurableSpace (I → ℝ))
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]
  change MeasurableSpace.comap (fun ω => e ω t) inferInstance ≤
    ⨆ s : I, MeasurableSpace.comap (fun ω => e ω s) inferInstance
  exact le_iSup (fun s : I => MeasurableSpace.comap (fun ω => e ω s) inferInstance) t
/-- Sampling an independent uniform time from a random continuous path has the law obtained by
evaluating the product of the path law and uniform measure. -/
theorem hasLaw_randomPath_at_independent_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → C(I, ℝ)} {U : Ω → I}
    (hX : AEMeasurable X P)
    (hU : HasLaw U (volume : Measure I) P)
    (hInd : IndepFun X U P) :
    HasLaw (fun ω => X ω (U ω))
      ((Measure.prod (P.map X) (volume : Measure I)).map
        (fun p : C(I, ℝ) × I => p.1 p.2)) P := by
  let μpair : Measure (C(I, ℝ) × I) := Measure.prod (P.map X) (volume : Measure I)
  have hpairMap : P.map (fun ω => (X ω, U ω)) = μpair := by
    rw [hInd.map_prod_eq_prod_map_map hX hU.aemeasurable, hU.map_eq]
  have hpair : HasLaw (fun ω => (X ω, U ω)) μpair P :=
    ⟨hX.prodMk hU.aemeasurable, hpairMap⟩
  let ev : C(I, ℝ) × I → ℝ := fun p => p.1 p.2
  have hev : Measurable ev := by
    dsimp [ev]
    fun_prop
  have hevLaw : HasLaw ev (μpair.map ev) μpair := hasLaw_map hev.aemeasurable
  have hcomp := hevLaw.comp hpair
  simpa [ev, Function.comp_def] using hcomp
end LISPowerLaw.Proofs.BridgeLaw

end
