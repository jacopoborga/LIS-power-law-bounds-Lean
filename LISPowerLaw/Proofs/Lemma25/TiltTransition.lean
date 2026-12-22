module

public import LISPowerLaw.Proofs.Lemma25.TiltIndependent
public import LISPowerLaw.Proofs.Lemma25.TiltMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Under the finite-time Esscher density, tests of the state at an earlier time
have the same expectation as under the density at that earlier time. -/
theorem finite_tilt_transition_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t n : ℝ≥0) (htn : t ≤ n)
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (η t ω) * Real.exp (aStar * η n ω - (n : ℝ) * a) ∂P =
      ∫ ω, φ (η t ω) * Real.exp (aStar * η t ω - (t : ℝ) * a) ∂P := by
  let δ : ℝ≥0 := n - t
  let F : ℝ → ℝ := fun x => φ x * Real.exp (aStar * x - (t : ℝ) * a)
  let G : ℝ → ℝ := fun x => Real.exp (aStar * x - (δ : ℝ) * a)
  have hnd : t + δ = n := by
    dsimp [δ]
    simpa [add_comm] using (tsub_add_cancel_of_le htn)
  have hηt := subordinator_time_aemeasurable P η ν hη t
  have hIncMeas : AEMeasurable (fun ω => η n ω - η t ω) P := by
    have hηn := subordinator_time_aemeasurable P η ν hη n
    exact hηn.sub hηt
  have hIndep : IndepFun (fun ω => η t ω)
      (fun ω => η n ω - η t ω) P := by
    simpa [hnd] using subordinator_state_increment_indep P η ν hη t δ
  have hFmeas : AEStronglyMeasurable F (P.map (η t)) := by
    have hExp : Measurable (fun x : ℝ => Real.exp (aStar * x - (t : ℝ) * a)) := by
      fun_prop
    exact (hφ.mul hExp).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable G (P.map (fun ω => η n ω - η t ω)) := by
    have hExp : Measurable (fun x : ℝ => Real.exp (aStar * x - (δ : ℝ) * a)) := by
      fun_prop
    exact hExp.aestronglyMeasurable
  have hGmoment := subordinator_increment_exponential_moment
    P η ν hη haStar hext hval t δ
  have hGmean : ∫ x, G x ∂(P.map (fun ω => η n ω - η t ω)) = 1 := by
    calc
      _ = ∫ ω, G (η n ω - η t ω) ∂P := by
        exact integral_map hIncMeas hGmeas
      _ = Real.exp (-(δ : ℝ) * a) *
          ∫ ω, Real.exp (aStar * (η (t + δ) ω - η t ω)) ∂P := by
        rw [show (fun ω => G (η n ω - η t ω)) = fun ω =>
          Real.exp (-(δ : ℝ) * a) *
            Real.exp (aStar * (η (t + δ) ω - η t ω)) by
              funext ω
              rw [hnd]
              dsimp [G]
              rw [← Real.exp_add]
              congr 1
              ring]
        rw [integral_const_mul]
      _ = 1 := by
        rw [hGmoment.2]
        rw [← Real.exp_add]
        simp
  have hFactor := hIndep.integral_fun_comp_mul_comp hηt hIncMeas hFmeas hGmeas
  have hFmap : ∫ x, F x ∂(P.map (η t)) = ∫ ω, F (η t ω) ∂P := by
    exact integral_map hηt hFmeas
  have hGmeanP : ∫ ω, G (η n ω - η t ω) ∂P = 1 := by
    calc
      _ = Real.exp (-(δ : ℝ) * a) *
          ∫ ω, Real.exp (aStar * (η (t + δ) ω - η t ω)) ∂P := by
        rw [show (fun ω => G (η n ω - η t ω)) = fun ω =>
          Real.exp (-(δ : ℝ) * a) *
            Real.exp (aStar * (η (t + δ) ω - η t ω)) by
              funext ω
              rw [hnd]
              dsimp [G]
              rw [← Real.exp_add]
              congr 1
              ring]
        rw [integral_const_mul]
      _ = 1 := by
        rw [hGmoment.2, ← Real.exp_add]
        simp
  calc
    _ = ∫ ω, F (η t ω) * G (η n ω - η t ω) ∂P := by
      congr 1
      funext ω
      dsimp [F, G]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      have hndR : (n : ℝ) = (t : ℝ) + (δ : ℝ) := by
        exact (congrArg NNReal.toReal hnd).symm
      rw [hndR]
      ring_nf
    _ = (∫ ω, F (η t ω) ∂P) *
          (∫ ω, G (η n ω - η t ω) ∂P) := hFactor
    _ = (∫ x, F x ∂(P.map (η t))) * 1 := by rw [← hFmap, hGmeanP]
    _ = _ := by
      simpa [F] using (integral_map hηt hFmeas)

/-- The finite-horizon tilted measures agree on the law of the state at every
earlier time. -/
theorem finite_tilt_marginal_consistent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t n : ℝ≥0) (htn : t ≤ n) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (η t ω) ∂(finiteTiltMeasure P η a aStar n) =
      ∫ ω, φ (η t ω) ∂(finiteTiltMeasure P η a aStar t) := by
  have hN := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval n (fun ω => φ (η t ω))
  have hT := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval t (fun ω => φ (η t ω))
  have htr := finite_tilt_transition_integral
    P η ν hη haStar hext hval t n htn φ hφ
  calc
    _ = ∫ ω, Real.exp (aStar * η n ω - (n : ℝ) * a) *
        φ (η t ω) ∂P := by simpa [finiteTiltMeasure] using hN
    _ = ∫ ω, φ (η t ω) *
        Real.exp (aStar * η n ω - (n : ℝ) * a) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          ring
    _ = ∫ ω, φ (η t ω) *
        Real.exp (aStar * η t ω - (t : ℝ) * a) ∂P := htr
    _ = ∫ ω, Real.exp (aStar * η t ω - (t : ℝ) * a) *
        φ (η t ω) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          ring
    _ = ∫ ω, φ (η t ω) ∂(finiteTiltMeasure P η a aStar t) := by
          symm
          simpa [finiteTiltMeasure] using hT

/-- Under the finite-time Esscher density, the joint law of two earlier states
agrees with its law under the density at the later observation time. -/
theorem finite_tilt_pair_transition_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (s t n : ℝ≥0) (hst : s ≤ t) (htn : t ≤ n)
    (φ : ℝ × ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (η s ω, η t ω) * Real.exp (aStar * η n ω - (n : ℝ) * a) ∂P =
      ∫ ω, φ (η s ω, η t ω) * Real.exp (aStar * η t ω - (t : ℝ) * a) ∂P := by
  let δ : ℝ≥0 := n - t
  let X : Ω → ℝ × ℝ := fun ω => (η s ω, η t ω)
  let Z : Ω → ℝ := fun ω => η n ω - η t ω
  let F : ℝ × ℝ → ℝ := fun x => φ x * Real.exp (aStar * x.2 - (t : ℝ) * a)
  let G : ℝ → ℝ := fun x => Real.exp (aStar * x - (δ : ℝ) * a)
  have hnd : t + δ = n := by
    dsimp [δ]
    simpa [add_comm] using (tsub_add_cancel_of_le htn)
  have hXmeas : AEMeasurable X P := by
    dsimp [X]
    exact (subordinator_time_aemeasurable P η ν hη s).prodMk
      (subordinator_time_aemeasurable P η ν hη t)
  have hZmeas : AEMeasurable Z P := by
    dsimp [Z]
    exact (subordinator_time_aemeasurable P η ν hη n).sub
      (subordinator_time_aemeasurable P η ν hη t)
  have hIndep : IndepFun X Z P := by
    simpa [X, Z] using subordinator_state_pair_future_indep P η ν hη s t n hst htn
  have hFmeas : AEStronglyMeasurable F (P.map X) := by
    have hExp : Measurable
        (fun x : ℝ × ℝ => Real.exp (aStar * x.2 - (t : ℝ) * a)) := by
      fun_prop
    exact (hφ.mul hExp).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable G (P.map Z) := by
    have hExp : Measurable (fun x : ℝ => Real.exp (aStar * x - (δ : ℝ) * a)) := by
      fun_prop
    exact hExp.aestronglyMeasurable
  have hGmoment := subordinator_increment_exponential_moment
    P η ν hη haStar hext hval t δ
  have hGmean : ∫ x, G x ∂(P.map Z) = 1 := by
    calc
      _ = ∫ ω, G (Z ω) ∂P := integral_map hZmeas hGmeas
      _ = Real.exp (-(δ : ℝ) * a) *
          ∫ ω, Real.exp (aStar * (η (t + δ) ω - η t ω)) ∂P := by
        rw [show (fun ω => G (Z ω)) = fun ω =>
          Real.exp (-(δ : ℝ) * a) *
            Real.exp (aStar * (η (t + δ) ω - η t ω)) by
              funext ω
              rw [hnd]
              dsimp [G, Z]
              rw [← Real.exp_add]
              congr 1
              ring]
        rw [integral_const_mul]
      _ = 1 := by
        rw [hGmoment.2, ← Real.exp_add]
        simp
  have hFactor := hIndep.integral_fun_comp_mul_comp hXmeas hZmeas hFmeas hGmeas
  have hFmap : ∫ x, F x ∂(P.map X) = ∫ ω, F (X ω) ∂P :=
    integral_map hXmeas hFmeas
  have hGmeanP : ∫ ω, G (Z ω) ∂P = 1 := by
    calc
      _ = Real.exp (-(δ : ℝ) * a) *
          ∫ ω, Real.exp (aStar * (η (t + δ) ω - η t ω)) ∂P := by
        rw [show (fun ω => G (Z ω)) = fun ω =>
          Real.exp (-(δ : ℝ) * a) *
            Real.exp (aStar * (η (t + δ) ω - η t ω)) by
              funext ω
              rw [hnd]
              dsimp [G, Z]
              rw [← Real.exp_add]
              congr 1
              ring]
        rw [integral_const_mul]
      _ = 1 := by
        rw [hGmoment.2, ← Real.exp_add]
        simp
  calc
    _ = ∫ ω, F (X ω) * G (Z ω) ∂P := by
      congr 1
      funext ω
      dsimp [F, G, X, Z]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      have hndR : (n : ℝ) = (t : ℝ) + (δ : ℝ) :=
        (congrArg NNReal.toReal hnd).symm
      rw [hndR]
      ring_nf
    _ = (∫ ω, F (X ω) ∂P) * (∫ ω, G (Z ω) ∂P) := hFactor
    _ = (∫ x, F x ∂(P.map X)) * 1 := by rw [← hFmap, hGmeanP]
    _ = _ := by
      simpa [F, X] using (integral_map hXmeas hFmeas)
/-- The two-time marginal of a finite-horizon tilt is independent of the
horizon once the horizon is after both observation times. -/
theorem finite_tilt_pair_marginal_consistent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (s t n : ℝ≥0) (hst : s ≤ t) (htn : t ≤ n)
    (φ : ℝ × ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (η s ω, η t ω) ∂(finiteTiltMeasure P η a aStar n) =
      ∫ ω, φ (η s ω, η t ω) ∂(finiteTiltMeasure P η a aStar t) := by
  have hN := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval n (fun ω => φ (η s ω, η t ω))
  have hT := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval t (fun ω => φ (η s ω, η t ω))
  have htr := finite_tilt_pair_transition_integral
    P η ν hη haStar hext hval s t n hst htn φ hφ
  calc
    _ = ∫ ω, Real.exp (aStar * η n ω - (n : ℝ) * a) *
        φ (η s ω, η t ω) ∂P := by
          simpa [finiteTiltMeasure] using hN
    _ = ∫ ω, φ (η s ω, η t ω) *
        Real.exp (aStar * η n ω - (n : ℝ) * a) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          ring
    _ = ∫ ω, φ (η s ω, η t ω) *
        Real.exp (aStar * η t ω - (t : ℝ) * a) ∂P := htr
    _ = ∫ ω, Real.exp (aStar * η t ω - (t : ℝ) * a) *
        φ (η s ω, η t ω) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          ring
    _ = ∫ ω, φ (η s ω, η t ω) ∂(finiteTiltMeasure P η a aStar t) := by
          symm
          simpa [finiteTiltMeasure] using hT
end LISPowerLaw.Proofs.Lemma25

end
