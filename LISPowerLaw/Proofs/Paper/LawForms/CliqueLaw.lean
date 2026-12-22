module

public import LISPowerLaw.Frozen.T55_lemma2_2_pathwise_setup
public import LISPowerLaw.Frozen.T57_lemma2_2_clique_pathwise
public import LISPowerLaw.Proofs.Paper.LawForms.PermutationLISLaw

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.LawForms

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.2, clique number at parameter `p` and permutation LIS at `p`. -/
theorem lem2_2_clique_law (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (M' : Ω' → ProbabilityMeasure (I × I))
    (Z' : ℕ → Ω' → I × I)
    (he'_meas : ∀ t : I, Measurable fun ω => e' ω t) (he' : IsBrownianExcursion e' P')
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P')
    (hes' : IndepFun (fun ω t => e' ω t) s' P')
    (hM'_meas : Measurable[_, borel _] M')
    (hM' : ∀ᵐ ω ∂P', (M' ω : Measure (I × I)) = sepPermuton (e' ω) (s' ω))
    (hZ'_meas : ∀ i, Measurable (Z' i)) (hZ' : IsCondIIDSample P' M' Z')
    (n : ℕ) :
    IdentDistrib
      (fun ω => (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum)
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)) P P' := by
  obtain ⟨M, Z, hM_meas, hM, hZ_meas, hZ_ae, hZ⟩ :=
    LISPowerLaw.Gates.lemma2_2_pathwise_setup p hp0 hp1 P e s U he_meas he hs hU hes hU_ind
  let W : ℕ → Ω → I × I := fun i ω => (U i ω, excPsi (e ω) (s ω) (U i ω))
  have hperm := permLIS_law_eq p hp0 hp1 P e s M Z he_meas he hs hes
    hM_meas hM hZ_meas hZ P' e' s' M' Z' he'_meas he' hs' hes' hM'_meas hM' hZ'_meas hZ' n
  have hWZ : (fun ω => permLIS (inducedPerm fun i : Fin n => W i ω)) =ᵐ[P]
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z i ω)) := by
    filter_upwards [ae_all_iff.mpr hZ_ae] with ω hω
    have hseq : (fun i : Fin n => W i ω) = (fun i : Fin n => Z i ω) := by
      funext i
      exact (hω i).symm
    rw [hseq]
  have hWlaw : IdentDistrib (fun ω => permLIS (inducedPerm fun i : Fin n => W i ω))
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)) P P' := by
    exact (IdentDistrib.of_ae_eq hperm.aemeasurable_fst hWZ.symm).symm.trans hperm
  have hpath := LISPowerLaw.Gates.lemma2_2_clique_pathwise p hp0 hp1 P e s U
    he_meas he hs hU hes hU_ind
  have hgraphW : (fun ω =>
      (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum) =ᵐ[P]
      (fun ω => permLIS (inducedPerm fun i : Fin n => W i ω)) := by
    filter_upwards [hpath n] with ω hω
    exact Nat.cast_injective hω
  have hgraph : IdentDistrib
      (fun ω => (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum)
      (fun ω => permLIS (inducedPerm fun i : Fin n => W i ω)) P P := by
    exact (IdentDistrib.of_ae_eq hWlaw.aemeasurable_fst hgraphW.symm).symm
  exact hgraph.trans hWlaw

end LISPowerLaw.Proofs.Paper.LawForms

end
