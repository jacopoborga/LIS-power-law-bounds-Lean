module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Export
public import LISPowerLaw.Proofs.KillingEstimates.ExponentialPassage

/-! Exact asymptotics for passage before an independent exponential killing time. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.5 gives the exact asymptotic for first passage before an independent exponential
killing time. -/
theorem independent_exponential_passage_isEquivalent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
    (hnonarith : IsNonArithmeticLevyPair d ν) (hν : ν ≠ 0)
    (a aStar : ℝ) (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : (d : ℝ) * (-aStar) + (∫ x, 1 - Real.exp (aStar * (x : ℝ)) ∂ν) = -a)
    (hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (aStar * (x : ℝ))) ν)
    (T : Ω → ℝ≥0∞) (hT : AEMeasurable T P)
    (hTail : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < T ω} = ENNReal.ofReal (Real.exp (-a * (t : ℝ))))
    (hPassMeas : ∀ x : ℝ, AEMeasurable
      (fun ω => firstPassageTime (fun u => η u ω) x) P)
    (hPassFinite : ∀ x : ℝ, 0 < x → P
      {ω | firstPassageTime (fun u => η u ω) x = ⊤} = 0)
    (hInd : ∀ x : ℝ, IndepFun (fun ω => firstPassageTime (fun u => η u ω) x) T P) :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun x => (P {ω | firstPassageTime (fun u => η u ω) x < T ω}).toReal)
        (fun x => c * Real.exp (-aStar * x)) := by
  have hL25 := LISPowerLaw.Proofs.Paper.Lemma25Exact.lem2_5_asymptotics
    P η d ν hη hnonarith hν a aStar ha haStar hext hval hderiv
  obtain ⟨c, hc, hEquiv⟩ := hL25.1 0 le_rfl
  refine ⟨c, hc.1, ?_⟩
  apply hEquiv.congr'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    let X : Ω → ℝ≥0∞ := fun ω => firstPassageTime (fun u => η u ω) x
    have hXfinite : ∀ᵐ ω ∂P, X ω ≠ ⊤ := by
      rw [ae_iff]
      simpa [X, ne_eq] using hPassFinite x hx
    have hprob := LISPowerLaw.Proofs.KillingEstimates.probability_lt_independent_exponential_ennreal
      P X T a (hPassMeas x) hT hXfinite (hInd x) hTail
    have hmap : ∫⁻ y, ENNReal.ofReal (Real.exp (-a * y.toReal)) ∂P.map X =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-a * (X ω).toReal)) ∂P := by
      exact lintegral_map' (by fun_prop) (hPassMeas x)
    have hfmeas : AEMeasurable (fun ω => Real.exp (-a * (X ω).toReal)) P := by
      fun_prop
    have hf0 : ∀ ω, 0 ≤ Real.exp (-a * (X ω).toReal) :=
      fun ω => le_of_lt (Real.exp_pos _)
    have hf1 : ∀ ω, Real.exp (-a * (X ω).toReal) ≤ 1 := by
      intro ω
      apply (Real.exp_le_one_iff).2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ENNReal.toReal_nonneg
    have hfint : Integrable (fun ω => Real.exp (-a * (X ω).toReal)) P := by
      refine Integrable.mono_nonneg (integrable_const (1 : ℝ)) hfmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hf1)
    have hreal : ENNReal.ofReal (∫ ω, Real.exp (-a * (X ω).toReal) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-a * (X ω).toReal)) ∂P := by
      exact ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hf0)
    have hprobReal : (P {ω | X ω < T ω}).toReal =
        ∫ ω, Real.exp (-a * (X ω).toReal) ∂P := by
      have hp : P {ω | X ω < T ω} = ENNReal.ofReal
          (∫ ω, Real.exp (-a * (X ω).toReal) ∂P) := hprob.trans (hmap.trans hreal.symm)
      rw [hp, ENNReal.toReal_ofReal]
      exact integral_nonneg_of_ae (Filter.Eventually.of_forall hf0)
    simpa [X] using hprobReal.symm
  · filter_upwards [] with x
    simp

end LISPowerLaw.Proofs.Paper.Asymptotics

end
