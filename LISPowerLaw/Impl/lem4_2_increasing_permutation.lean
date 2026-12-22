module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.LawForms.Lemma42

/-! Provider of `LISPowerLaw.Paper.lem4_2_increasing_permutation` (frozen in `LISPowerLaw/Frozen/T192_lem4_2_increasing_permutation.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.LawForms.lem4_2_increasing_permutation`. -/
theorem lem4_2_increasing_permutation (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P) :
    ∀ (n : ℕ) (hn : 0 < n),
      let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
      ∀ᵐ ω ∂P, ∀ Λ : Finset (Fin n),
        (∀ i ∈ Λ, (taggedHittingTime (e ω) (V i ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V i ω)) →
        (Λ : Set (Fin n)).Pairwise (fun i j =>
          Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
            (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε))) →
        (inducedPerm fun k : Fin Λ.card =>
          let t := V (Λ.orderEmbOfFin rfl k) ω
          (t, excPsi (e ω) (s ω) t)) = 1 :=

  by apply LISPowerLaw.Proofs.Paper.LawForms.lem4_2_increasing_permutation <;> assumption

end LISPowerLaw.Impl

end
