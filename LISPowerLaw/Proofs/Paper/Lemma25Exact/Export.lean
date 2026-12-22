module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.TiltedTail
public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Upper

/-!
# Lemma 2.5, exact first-passage asymptotics

1. Compare each marginal with a driftless process translated by the deterministic drift.
2. Telescope the grid crossings using stationary independent increments. At the endpoint
   the stopped density has expectation at most one by Fatou's lemma.
3. For a nonnegative penalty pass to the time integral using upper and lower sums.
   The fixed-time tilt turns this integral into an exponential tail of the tilted potential.
4. Sample the translated tilted process at exponential times. The jump measure gives
   its mean and rules out lattice support. Laplace uniqueness identifies its renewal measure.
5. Apply Blackwell's theorem to the exponential average of interval masses. Strictness
   of the exponential tangent inequality on positive jumps gives a constant below one.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open LISPowerLaw LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.5, L803–816. The endpoint moment convention is P2 #5. -/
theorem lem2_5_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
    (hnonarith : IsNonArithmeticLevyPair d ν) (hν : ν ≠ 0)
    (a aStar : ℝ) (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : (d : ℝ) * (-aStar) + (∫ x, 1 - Real.exp (aStar * (x : ℝ)) ∂ν) = -a)
    (hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (aStar * x)) ν) :
    let weight := fun (b x : ℝ) (ω : Ω) =>
      let S := firstPassageTime (fun u => η u ω) x
      Real.exp (-a * S.toReal - b * η S.toNNReal ω)
    (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧
      Asymptotics.IsEquivalent atTop (fun x => ∫ ω, weight b x ω ∂P)
        (fun x => c * Real.exp (-(aStar + b) * x))) ∧
    ∀ b : ℝ, -aStar < b → ∀ x : ℝ, 0 < x →
      Integrable (weight b x) P ∧
        (∫ ω, weight b x ω ∂P) ≤ Real.exp (-(aStar + b) * x) :=
  by
  have hi : Integrable (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(z : ℝ))) ν := by
    simpa using (hη.2.2.2 0 1 zero_le_one).2.1
  have := sigmaFinite_of_integrable_pos (by fun_prop) hi
    (fun z => sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos z.2)))
  obtain ⟨Ω', m', Q, X, _, hX⟩ := PoissonTime.exists_isSubordinatorLM hi
  have hv : (∫ z, 1 - Real.exp (aStar * (z : ℝ)) ∂ν) = -(a - d * aStar) := by linarith
  have : SigmaFinite (tiltedLevy ν aStar) := by unfold tiltedLevy; infer_instance
  obtain ⟨Ω'', m'', R, Y, hm, hY⟩ :=
    PoissonTime.exists_isSubordinatorLM (tiltedLevy_integrable_defect hX hext hv)
  have hn := nonarith_tilt haStar hnonarith
  have hnt := tiltedLevy_ne_zero hν aStar
  have hit := tilted_int hderiv
  constructor
  · intro b hb
    let k := aStar + b
    let ρ := exponent d (tiltedLevy ν aStar) k
    let m := rate d (tiltedLevy ν aStar)
    have hk : 0 < k := add_pos_of_pos_of_nonneg haStar hb
    obtain ⟨hp, hlt⟩ := exponent_bounds hY hit hnt d hk
    have hkm : 0 < k * m := hp.trans hlt
    let c := ρ / (k*m)
    have hc : 0 < c := div_pos hp hkm
    refine ⟨c, ⟨hc, (div_lt_one hkm).mpr hlt⟩, ?_⟩
    apply (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun x => mul_ne_zero hc.ne' (Real.exp_pos _).ne')).mpr
    have H := ((sampled_limit hY hm hnt hn hit hk).const_mul ρ).div_const c
    have he : ρ * (1 / (k*m)) / c = 1 := by rw [mul_one_div, div_self hc.ne']
    change Tendsto _ _ (𝓝 (ρ * (1 / (k*m)) / c)) at H
    rw [he] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change ρ * (Real.exp (k*x) * _) / c =
      (∫ ω, passageWeight η a b x ω ∂P) / (c * Real.exp (-k*x))
    rw [passage_potential hη hX haStar hext hval hY hm hν ha hb hp hx,
      neg_mul, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]
    unfold ρ k
    ring
  · intro b hb x hx
    exact passage_upper hη hν hx (density_moment hη hX haStar hext hval) hb

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end
