module

public import Mathlib
public import LISPowerLaw.Proofs.Branching.FixedHeight
public import LISPowerLaw.Proofs.StrongBranching.DyadicApprox
public import LISPowerLaw.Proofs.StrongBranching.StoppingStrata
public import LISPowerLaw.Proofs.StrongBranching.CellRationalLimit
public import LISPowerLaw.Proofs.StrongBranching.PastMonotonicity
public import LISPowerLaw.Proofs.StrongBranching.ChildConvergence
public import LISPowerLaw.Proofs.StrongBranching.MeasurableExtension
public import LISPowerLaw.Proofs.StrongBranching.DyadicChildTag
public import LISPowerLaw.Proofs.StrongBranching.LiveTag
public import LISPowerLaw.Proofs.StrongBranching.DyadicCellMembership
public import LISPowerLaw.Proofs.StrongBranching.PastCellEndpoints
public import LISPowerLaw.Proofs.StrongBranching.CellEndpointClass
public import LISPowerLaw.Proofs.StrongBranching.DyadicGoodStratum
public import LISPowerLaw.Proofs.StrongBranching.EventualDyadicGood
public import LISPowerLaw.Proofs.StrongBranching.DyadicBR1
public import LISPowerLaw.Proofs.StrongBranching.PastNullMeasurable

public import LISPowerLaw.Proofs.StrongBranching.RecordLimit

/-! Proof of strong branching at a finite stopping height on the specified event.

1. Split each good dyadic mesh into deterministic strata and sum BR1 on them.
2. Use uniform convergence and bounded continuous tests to identify the unsigned
   child laws. A strict signed minimum persists in all sufficiently close cells.
3. For each probe, the unsigned law fixes the mass on which a minimum exists.
   Thus extra probes disappear in measure. Take one subsequence for all tags and
   probes and use uniqueness of the sign at a given minimum.
4. Apply bounded continuous tests again to the joint path, sign and position records.
   Measure uniqueness and measurable decoding give the stated product-space tests.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- **Strong branching property and self-similarity** of the signed excursion at a stopping
height, seen from `k` uniform tags. -/
theorem excursion_strong_branching
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (k : ℕ) (U : Fin k → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (τ : Ω → EReal)
    (hτ : ∀ h : ℝ, ∀ hh : 0 ≤ h, MeasurableSet[branchingPast e s U ⟨h, hh⟩] {ω | τ ω ≤ h})
    (J : Finset (Fin k)) (π : Fin k → Fin k) (A : Set Ω) (hA : MeasurableSet A)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))
    (hAJ : ∀ ω ∈ A, ∃ h : ℝ, τ ω = h ∧ 0 ≤ h ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J, (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j))
    (φ : (J → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω in A, φ (fun i =>
        if hlt : sInf (taggedCell (e ω) (U i ω) (τ ω).toReal) <
            sSup (taggedCell (e ω) (U i ω) (τ ω).toReal) then
          cellChild (e ω) (s ω) _ _ hlt (τ ω).toReal (U i ω)
        else ((0, fun _ _ => False), 0)) ∂P =
      P A * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin k => P.map fun ω =>
            ((fun t => e ω t : I → ℝ), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)).prod
          (Measure.pi fun _ : J => (volume : Measure ℝ).restrict (Set.Icc 0 1))) := by
  -- The stopped-event hypothesis already gives all sublevel events needed on A.
  have _ := hτ
  by_cases hzero : P A = 0
  · rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure, hzero, zero_mul]
  have hmass : P.restrict A Set.univ ≠ 0 := by simpa using hzero
  have hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal) := by
    intro ω hω
    obtain ⟨r, hr, _⟩ := hAJ ω hω
    exact ⟨r, hr⟩
  have hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal := by
    intro ω hω
    obtain ⟨r, hr, hr0, _⟩ := hAJ ω hω
    simpa only [hr, EReal.toReal_coe] using hr0
  have hgood : ∀ᵐ ω ∂P.restrict A, 0 ≤ (τ ω).toReal ∧ ∀ i : J,
      sInf (taggedCell (e ω) (U i ω) (τ ω).toReal) <
      sSup (taggedCell (e ω) (U i ω) (τ ω).toReal) := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    refine ⟨hnonneg ω hω, fun i => ?_⟩
    obtain ⟨r, hr, _, hlive, _⟩ := hAJ ω hω
    rw [hr, EReal.toReal_coe]
    exact (taggedFragmentLength_pos_iff_cellWidth _ _ _).mp ((hlive i).mp i.property)
  have hcover : ∀ᵐ ω ∂P.restrict A, ∀ᶠ n in atTop, ω ∈ goodMesh e U τ J π A n := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact (eventually_stoppingHeight_dyadic_hAJ e U τ A J π hAJ ω hω).mono
      fun _ hn => ⟨hω, hn⟩
  have hmesh := goodMesh_law P p hp0 hp1 e s k U he_meas he hs hes hU hU_ind
    τ J π A hA hAτ hAJ
  have hm := aemeasurable_dyadic_records p e s U (ContinuousMap.measurable_iff_eval.mpr he_meas)
    hs hU τ J A hAτ hfinite hnonneg
  have hlim := lintegral_dyadic_record_limit e s U J (fun ω => (τ ω).toReal) hmass
    (ae_restrict_of_ae (Regularity.ae_localMin_strict_distinct he_meas he)) hgood
    (fun n => (hmesh n).1) hcover hm (referenceLaw P e s J π)
    (fun n => (hmesh n).2) φ hφ
  rw [Measure.restrict_apply_univ, lintegral_referenceLaw _ _ _ _ _ _ hφ] at hlim
  exact hlim

end LISPowerLaw.Proofs.StrongBranching

end
