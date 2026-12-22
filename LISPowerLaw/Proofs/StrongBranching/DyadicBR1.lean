module

public import Mathlib
public import LISPowerLaw.Proofs.Branching.FixedHeight
public import LISPowerLaw.Proofs.StrongBranching.DyadicGoodStratum

/-! BR1 applied on one dyadic stratum where the prescribed live-cell partition holds. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- The BR1 identity holds on each dyadic stopping stratum intersected with the good hAJ event. -/
theorem excursion_branching_fixed_dyadicGoodStratum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (k : ℕ) (U : Fin k → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (τ : Ω → EReal) (A : Set Ω) (n m : ℕ)
    (J : Finset (Fin k)) (π : Fin k → Fin k)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        (A ∩ {ω | τ ω ≤ (h : EReal)}))
    (hAJ : ∀ ω ∈ A, ∃ h : ℝ, τ ω = (h : EReal) ∧ 0 ≤ h ∧
      (∀ i : Fin k, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j))
    (φ : (J → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) :
    let h : ℝ := (m : ℝ) / (2 : ℝ) ^ n
    let B : Set Ω := A ∩
      {ω | dyadicCeiling ((τ ω).toReal) n = (m : ℝ) / (2 : ℝ) ^ n} ∩
      {ω | (∀ i : Fin k,
        (i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h)) ∧
        ∀ i ∈ J, ∀ j ∈ J,
          (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)}
    ∫⁻ ω in B, φ (fun i =>
        if hlt : sInf (taggedCell (e ω) (U i ω) h) <
            sSup (taggedCell (e ω) (U i ω) h) then
          cellChild (e ω) (s ω) _ _ hlt h (U i ω)
        else ((0, fun _ _ => False), 0)) ∂P =
      P B * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin k => P.map fun ω =>
            ((fun t => e ω t : I → ℝ), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)).prod
          (Measure.pi fun _ : J => (volume : Measure ℝ).restrict (Set.Icc 0 1))) := by
  dsimp
  let h : ℝ := (m : ℝ) / (2 : ℝ) ^ n
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal) := by
    intro ω hω
    obtain ⟨r, hr, -, -, -⟩ := hAJ ω hω
    exact ⟨r, hr⟩
  have hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal := by
    intro ω hω
    obtain ⟨r, hr, hnr, -, -⟩ := hAJ ω hω
    simpa [hr] using hnr
  let B : Set Ω := A ∩
    {ω | dyadicCeiling ((τ ω).toReal) n = (m : ℝ) / (2 : ℝ) ^ n} ∩
    {ω | (∀ i : Fin k,
      (i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h)) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)}
  have hB : MeasurableSet[branchingPast e s U ⟨h, hh⟩] B := by
    have hmeas := measurableSet_finiteDyadic_hAJStratum e s U τ A n m J π
      hfinite hnonneg hAτ
    simpa [B, h] using hmeas
  have hBgood : ∀ ω ∈ B,
      (∀ i : Fin k, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j) := by
    intro ω hω
    exact hω.2
  exact LISPowerLaw.Proofs.Branching.excursion_branching_fixed P p hp0 hp1
    e s k U he_meas he hs hes hU hU_ind h hh J π B hB hBgood φ hφ

end LISPowerLaw.Proofs.StrongBranching

end
