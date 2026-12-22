module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Weighted
public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Lattice

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set Renewal

theorem weighted_renewal_limit [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hn : ∀ i, 0 ≤ᵐ[P] X i)
    (hi : Integrable (X 0) P)
    (hl : ∀ r : ℝ, 0 < r → P {ω | ∀ n : ℤ, X 0 ω ≠ n * r} ≠ 0)
    (hk : 0 < k) :
    Tendsto (fun x => Real.exp (k*x) *
      (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-k*z)) ∂renewalMeasure P X).toReal)
      atTop (𝓝 (1/(k * ∫ ω, X 0 ω ∂P))) := by
  have : SFinite (renewalMeasure P X) := by unfold renewalMeasure; infer_instance
  obtain ⟨C,hC⟩ := cumulative_increment_bound P X hm hind hid hn hl 1 zero_lt_one
  refine weighted_limit (integral_pos_of_nonlattice P (X 0) (hm 0) (hn 0) hi hl)
    (renewalMeasure_Iic_lt_top P X hm hind hid hn hl) C.coe_nonneg hC ?_ hk
  intro t ht
  refine (blackwell_renewal P X hm hind hid hn hi hl t ht).congr' ?_
  exact Eventually.of_forall fun x => (renewalMeasure_apply P X hm _ measurableSet_Ioc).symm

theorem weighted_potential_limit {F U : Measure ℝ} [IsProbabilityMeasure F]
    (hn : ∀ᵐ x ∂F, 0 ≤ x) (hi : Integrable (fun x => x) F)
    (hl : ∀ r : ℝ, 0 < r → F {x | ∀ n : ℤ, x ≠ n * r} ≠ 0)
    (hU : ∀ᵐ x ∂U, 0 ≤ x) {φ : ℝ → ℝ}
    (hp : ∀ q, 0 < q → 0 < φ q)
    (hu : ∀ q, 0 < q → lap U q = ENNReal.ofReal (1 / φ q))
    (hf : ∀ q, 0 < q → lap F q = ENNReal.ofReal (1 / (1 + φ q)))
    (hk : 0 < k) :
    Tendsto (fun x => Real.exp (k*x) *
      (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-k*z)) ∂U).toReal)
      atTop (𝓝 (1/(k * ∫ y, y ∂F))) := by
  let Q := Measure.infinitePi (fun _ : ℕ => F)
  let X := fun (i : ℕ) (ω : ℕ → ℝ) => ω i
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hm (i) : Measurable (X i) := measurable_pi_apply i
  have hmap (i) : Q.map (X i) = F := Measure.infinitePi_map_eval _ i
  have hind : iIndepFun X Q :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (by fun_prop)
  have hid (i) : IdentDistrib (X i) (X 0) Q Q :=
    ⟨(hm i).aemeasurable,(hm 0).aemeasurable,(hmap i).trans (hmap 0).symm⟩
  have hn' (i) : 0 ≤ᵐ[Q] X i :=
    (ae_map_iff (hm i).aemeasurable measurableSet_Ici).mp (by rwa [hmap])
  have hl' (r : ℝ) (hr : 0 < r) : Q {ω | ∀ n : ℤ, X 0 ω ≠ n * r} ≠ 0 := by
    have hs : MeasurableSet {x : ℝ | ∀ n : ℤ, x ≠ n*r} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun measurable_id measurable_const).compl
    have H := hl r hr
    rw [← hmap 0, Measure.map_apply (hm 0) hs] at H
    exact H
  have hi' : Integrable (X 0) Q :=
    (integrable_map_measure (g := fun y : ℝ => y) (by fun_prop) (hm 0).aemeasurable).mp
      (by rwa [hmap])
  have he := potential_renewal hm hind hid hn' hU hp hu (by rwa [hmap])
  have H := weighted_renewal_limit hm hind hid hn' hi' hl' hk
  have hm' : (∫ y, y ∂F) = ∫ ω, X 0 ω ∂Q := by
    rw [← hmap 0, integral_map (hm 0).aemeasurable (by fun_prop)]
  rw [hm']
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hz : (Measure.dirac (0 : ℝ)).restrict (Ioi x) = 0 := Measure.restrict_eq_zero.mpr (by simp [hx.not_gt])
  rw [← he, Measure.restrict_add, hz, zero_add]

theorem sampled_limit [SigmaFinite ν] (h : IsSubordinatorLM η P ν)
    (hm : ∀ t, Measurable (η t)) (hν : ν ≠ 0) (hn : IsNonArithmeticLevyPair d ν)
    (hi : Integrable (fun z : Ioi (0 : ℝ) => (z : ℝ)) ν) (hk : 0 < k) :
    Tendsto (fun x => Real.exp (k*x) *
      (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-k*z)) ∂sampled η P d 0).toReal)
      atTop (𝓝 (1/(k * rate d ν))) := by
  have := sampled_prob h hm d
  have hp (q : ℝ) (hq : 0 < q) := (exponent_bounds h hi hν d hq).1
  obtain ⟨hint,he⟩ := sample_mean h hi hm d
  rw [← he]
  refine weighted_potential_limit (sampled_nonneg h hm d 1) hint
    (sampled_nonlattice h hm hn hi) (sampled_nonneg h hm d 0) hp ?_ ?_ hk
  · intro q hq
    simpa only [zero_add] using sampled_lap h hm d (p := 0) hq.le (by simpa using hp q hq)
  · intro q hq
    exact sampled_lap h hm d hq.le (add_pos zero_lt_one (hp q hq))

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

