module

public import LISPowerLaw.Proofs.TaggedLaw.Export
public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicDrift
public import LISPowerLaw.Proofs.Lemma25.TiltMoment

/-! Project finiteness at time one from the tagged representation. For nonnegative
arguments use the subordinator transform directly. For negative arguments first
integrate the Lévy exponential difference, then apply the exponential moment formula.
In both cases take the logarithm of a strictly positive exponential. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.PSSMP

open LISPowerLaw
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 2.3, (2.4), L785–789. D64 supplies the displayed density on (0,∞). -/
theorem prop2_3_laplace_exponent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    (∀ᵐ ω ∂P, taggedLampertiXi (e ω) (U ω) 1 ≠ ⊤) ∧
    ∀ q : ℝ, -(1 / 2 : ℝ) < q →
      let ξ₁ := fun ω => (taggedLampertiXi (e ω) (U ω) 1).toReal
      Integrable (fun ω => Real.exp (-q * ξ₁ ω)) P ∧
      0 < (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) ∧
      Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))) levyMeasureTagged ∧
      -Real.log (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) =
        ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂levyMeasureTagged :=
by
  obtain ⟨hfin, hsub, _⟩ := TaggedLaw.prop2_3_law_tagged P e U he_meas he hU hU_ind
  refine ⟨hfin.mono fun _ h => h 1, ?_⟩
  intro q hq ξ₁
  let f := fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))
  have hm : Integrable (fun ω => Real.exp (-q * ξ₁ ω)) P ∧
      Integrable f levyMeasureTagged ∧
      (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) = Real.exp (-(∫ x, f x ∂levyMeasureTagged)) := by
    rcases le_or_gt 0 q with h | h
    · simpa only [NNReal.coe_one, neg_one_mul] using hsub.2.2.2.2 1 q h
    · have hi := BalancedPoisson.integrable_exp_sub_levyMeasureTagged (-q)
        (neg_lt.mp hq)
      obtain ⟨hm, heq⟩ := Lemma25.exponential_moment_subordinator P
        (fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal) levyMeasureTagged hsub
        (a := -(∫ x, f x ∂levyMeasureTagged)) (neg_pos.mpr h) hi (neg_neg _).symm 1
      refine ⟨hm, ?_, ?_⟩
      · exact hi.neg.congr (Filter.Eventually.of_forall fun _ => neg_sub _ _)
      · simpa only [NNReal.coe_one, one_mul] using heq
  refine ⟨hm.1, ?_, hm.2.1, ?_⟩
  · rw [hm.2.2]
    exact Real.exp_pos _
  · rw [hm.2.2, Real.log_exp, neg_neg]

end LISPowerLaw.Proofs.Paper.PSSMP

end
