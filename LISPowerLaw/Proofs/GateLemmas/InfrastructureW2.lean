module

public import Mathlib
public import LISPowerLaw.Proofs.LawTransfer.LISChoice
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.Regularity.Measurability

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace LISPowerLaw.Proofs.GateLemmas

open LISPowerLaw

theorem sample_marginals
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (W : ℕ → Ω → I)
    (hW : HasLaw (fun ω i => W i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hWind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => W i ω) P) :
    (∀ i : ℕ, HasLaw (W i) (volume : Measure I) P ∧
      IndepFun (W i) (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) ∧
    (∀ i j : ℕ, i ≠ j → IndepFun (W i) (W j) P ∧
      IndepFun (fun ω => (W i ω, W j ω)) (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) := by
  constructor
  · intro i
    let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
    have hEval : HasLaw (fun v : ℕ → I => v i) (volume : Measure I) μ := by
      refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
      exact Measure.infinitePi_map_eval _ i
    have hWi : HasLaw (W i) (volume : Measure I) P := hEval.comp hW
    have hInd : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (W i) P :=
      hWind.comp measurable_id (measurable_pi_apply i)
    exact ⟨hWi, hInd.symm⟩
  · intro i j hij
    let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
    let pair : Ω → I × I := fun ω => (W i ω, W j ω)
    let evalPair : (ℕ → I) → I × I := fun w => (w i, w j)
    have hPair : HasLaw evalPair (volume.prod volume) μ := by
      refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable, ?_⟩
      exact Measure.infinitePi_map_eval_prod hij
    have hPairLaw : HasLaw pair (volume.prod volume) P := by
      convert hPair.comp hW using 1
      rfl
    have hEval_i : HasLaw (fun v : ℕ → I => v i) (volume : Measure I) μ := by
      refine ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have hEval_j : HasLaw (fun v : ℕ → I => v j) (volume : Measure I) μ := by
      refine ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
    have hWi : HasLaw (W i) (volume : Measure I) P := hEval_i.comp hW
    have hWj : HasLaw (W j) (volume : Measure I) P := hEval_j.comp hW
    have hIndPair : IndepFun (W i) (W j) P := by
      apply (indepFun_iff_map_prod_eq_prod_map_map hWi.aemeasurable hWj.aemeasurable).2
      rw [hPairLaw.map_eq, hWi.map_eq, hWj.map_eq]
    have hIndState : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) pair P :=
      hWind.comp measurable_id ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact ⟨hIndPair, hIndState.symm⟩

private theorem indepFun_prod_factor {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hz : AEMeasurable z P)
    (hX : IndepFun x (fun ω => (y ω, z ω)) P) (hYZ : IndepFun y z P) :
    IndepFun (fun ω => (x ω, y ω)) z P := by
  let μX := P.map x
  let μY := P.map y
  let μZ := P.map z
  have hmapXPair : P.map (fun ω => (x ω, (y ω, z ω))) = μX.prod (μY.prod μZ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hx (hy.prodMk hz)] at hX
    rw [hX, (indepFun_iff_map_prod_eq_prod_map_map hy hz).1 hYZ]
  have hmapTriple : P.map (fun ω => ((x ω, y ω), z ω)) = (μX.prod μY).prod μZ := by
    calc
      P.map (fun ω => ((x ω, y ω), z ω)) =
          Measure.map MeasurableEquiv.prodAssoc.symm (P.map (fun ω => (x ω, (y ω, z ω)))) := by
        have hfun : (fun ω => ((x ω, y ω), z ω)) =
            MeasurableEquiv.prodAssoc.symm ∘ (fun ω => (x ω, (y ω, z ω))) := by
          funext ω
          rfl
        rw [hfun]
        rw [← MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable.map_map_of_aemeasurable
          (hx.prodMk (hy.prodMk hz))]
      _ = Measure.map MeasurableEquiv.prodAssoc.symm (μX.prod (μY.prod μZ)) := by rw [hmapXPair]
      _ = (μX.prod μY).prod μZ := by
        have hassoc : Measure.map MeasurableEquiv.prodAssoc ((μX.prod μY).prod μZ) =
            μX.prod (μY.prod μZ) := Measure.prodAssoc_prod
        rw [← hassoc, MeasurableEquiv.map_symm_map]
  have hmapXY : P.map (fun ω => (x ω, y ω)) = μX.prod μY := by
    have hproj : P.map (fun ω => (x ω, y ω)) =
        Measure.map Prod.fst (P.map (fun ω => ((x ω, y ω), z ω))) := by
      have hfun : (fun ω => (x ω, y ω)) =
          Prod.fst ∘ (fun ω => ((x ω, y ω), z ω)) := by
        funext ω
        rfl
      rw [hfun]
      rw [← measurable_fst.aemeasurable.map_map_of_aemeasurable ((hx.prodMk hy).prodMk hz)]
    rw [hproj, hmapTriple, Measure.map_fst_prod, measure_univ, one_smul]
  have hmapZ : P.map z = μZ := rfl
  apply (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2
  rw [hmapTriple, hmapXY, hmapZ]

theorem tag_sample_split
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (hs_meas : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hUind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    HasLaw (fun ω i => U (i + 1) ω)
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U (i + 1) ω) P ∧
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, U 0 ω))
      (fun ω i => U (i + 1) ω) P := by
  let X : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  let tail : Ω → ℕ → I := fun ω i => U (i + 1) ω
  let shift : (ℕ → I) → ℕ → I := fun u i => u (i + 1)
  have hshiftMeas : Measurable shift := measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)
  have hshiftLaw : HasLaw shift
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) := by
    refine ⟨hshiftMeas.aemeasurable, ?_⟩
    have hinj : Function.Injective (fun i : ℕ => i + 1) := by
      intro i j hij
      exact Nat.add_right_cancel hij
    simpa [shift] using
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ => (volume : Measure I)) hinj)
  have hTailLaw : HasLaw tail
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P := hshiftLaw.comp hU
  have hstateTail : IndepFun X tail P := hUind.comp measurable_id hshiftMeas
  have hstateAEM : AEMeasurable X P :=
    (measurable_pi_iff.2 he_meas).aemeasurable.prodMk hs_meas
  have hheadAEM : AEMeasurable (fun ω => U 0 ω) P := hU.aemeasurable.eval 0
  have htailAEM : AEMeasurable tail P := hshiftMeas.aemeasurable.comp_aemeasurable hU.aemeasurable
  have hheadTail : IndepFun (fun ω => U 0 ω) tail P := by
    let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
    have hheadLaw : HasLaw (fun u : ℕ → I => u 0) (volume : Measure I) Pi := by
      exact ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
    have hshiftLawPi : HasLaw shift Pi Pi := hshiftLaw
    have hcoordInd : iIndepFun (fun i (u : ℕ → I) => u i) Pi :=
      iIndepFun_infinitePi (X := fun _ (x : I) => x) (by fun_prop)
    let S : Set ℕ := {0}
    let T : Set ℕ := Set.range (fun i : ℕ => i + 1)
    have hST : Disjoint S T := by
      rw [Set.disjoint_left]
      intro i hi hj
      simp only [S, Set.mem_singleton_iff] at hi
      rcases hj with ⟨j, rfl⟩
      simp at hi
    let headMap : (S → I) → I := fun f => f ⟨0, by simp [S]⟩
    let tailMap : (T → I) → ℕ → I := fun f i => f ⟨i + 1, ⟨i, rfl⟩⟩
    have hSetInd := hcoordInd.indepFun_set S T hST (fun i => measurable_pi_apply (i : ℕ))
    have hheadMapMeas : Measurable headMap := measurable_pi_apply _
    have htailMapMeas : Measurable tailMap := measurable_pi_iff.2 fun i =>
      measurable_pi_apply (⟨i + 1, ⟨i, rfl⟩⟩ : T)
    have hPiInd : IndepFun (fun u : ℕ → I => u 0) shift Pi := by
      have hheadFun : (fun u : ℕ → I => u 0) =
          headMap ∘ (fun a (i : S) => a i) := by
        funext u
        rfl
      have htailFun : shift = tailMap ∘ (fun a (i : T) => a i) := by
        funext u i
        rfl
      rw [hheadFun, htailFun]
      exact hSetInd.comp hheadMapMeas htailMapMeas
    have hPairLaw : HasLaw (fun u : ℕ → I => (u 0, shift u)) (volume.prod Pi) Pi :=
      hPiInd.hasLaw_prod hheadLaw hshiftLawPi
    have hheadLawP : HasLaw (fun ω => U 0 ω) (volume : Measure I) P := hheadLaw.comp hU
    have htailLawP : HasLaw tail Pi P := hshiftLaw.comp hU
    have hPairLawP : HasLaw (fun ω => (U 0 ω, tail ω)) (volume.prod Pi) P := by
      convert hPairLaw.comp hU using 1
      rfl
    apply (indepFun_iff_map_prod_eq_prod_map_map hheadAEM htailAEM).2
    rw [hPairLawP.map_eq, hheadLawP.map_eq, htailLawP.map_eq]
  have hstateHeadTail : IndepFun X (fun ω => (U 0 ω, tail ω)) P := by
    have hsplit : Measurable fun u : ℕ → I => (u 0, shift u) :=
      (measurable_pi_apply 0).prodMk hshiftMeas
    exact hUind.comp measurable_id hsplit
  have hlast := indepFun_prod_factor X (fun ω => U 0 ω) tail
    hstateAEM hheadAEM htailAEM hstateHeadTail hheadTail
  have hlast' := hlast.comp MeasurableEquiv.prodAssoc.measurable measurable_id
  exact ⟨hTailLaw, hstateTail, hlast'⟩

theorem excPrec_iff_excPsi_lt (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (_hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P) :
    ∀ i j : ℕ, i ≠ j → ∀ᵐ ω ∂P, (ExcPrec (e ω) (s ω) (V i ω) (V j ω) ↔
      excPsi (e ω) (s ω) (V i ω) < excPsi (e ω) (s ω) (V j ω)) := by
  have heC : Measurable e := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he_meas
  have hR4 : ∀ᵐ ω ∂P, LISPowerLaw.Proofs.Lemma22.HasR4Minimum (e ω) := by
    simpa only [LISPowerLaw.Proofs.Lemma22.HasR4Minimum] using
      LISPowerLaw.Proofs.Regularity.ae_uniqueMin_of_isBrownianExcursion he_meas he
  have hUind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => V i ω) P :=
    LISPowerLaw.Proofs.LawTransfer.indepFun_continuousState_of_raw e s V hVind
  intro i j hij
  exact LISPowerLaw.Proofs.Lemma22.ae_excPrec_iff_excPsi_lt_random_iid_pair
    e s V heC hs.aemeasurable hV hUind hR4 hij

end LISPowerLaw.Proofs.GateLemmas

end
