module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Distinct
public import LISPowerLaw.Proofs.TwoTagBranching.T155SameCell
public import LISPowerLaw.Proofs.TwoTagBranching.T155Separating
public import LISPowerLaw.Proofs.TwoTagBranching.T155Stopping
public import LISPowerLaw.Proofs.TwoTagBranching.T155ProductBound
public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildTransfer
public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildPairBound
public import LISPowerLaw.Proofs.TwoTagBranching.T155BranchingExtension
public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildMeasurability
public import LISPowerLaw.Proofs.TwoTagBranching.T155Subordinator
public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildLaw

/-! Conditional proof of T155 from the approved open-gate inputs.

For equal cells use the first moment at exponent one. For distinct cells, transfer survival
to the two normalized children and apply strong branching on stopped length strata. Integrate
the resulting inverse powers by sibling selection and tagged jump compensation. T119 and
T126 suffice for this last step, so T120 is retained only for the prescribed signature. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u
/-- Splitting at distinct tagged cells leaves the already-controlled equal-cell contribution. -/
theorem twoTag_split_event_small_epsilon
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P) (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ)) (hε : (ε : ℝ) ≤ 1)
    (hInt : Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P)
    (hMoment : (∫ ω, (if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
      (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω))} ≤
      P ({ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω))} ∩
        {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
          taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}) +
        ENNReal.ofReal ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  let A : Set Ω := {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω)) ∧
    ((taggedHittingTime (e ω) (V ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V ω))}
  let G : Set Ω := {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
    taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}
  have hEqualBound := twoTag_equal_cell_branch_small_epsilon P p hp0 hp1 e s U V
    he_meas hs_meas he hU hV hUV hUVind h156 h163 ε hε hInt hMoment
  have hcomplement : P (A ∩ Gᶜ) = P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω)) ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} := by
    congr 1
    ext ω
    simp [A, G, and_assoc]
  calc
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω))} = P A := rfl
    _ ≤ P (A ∩ G) + P (A ∩ Gᶜ) := probability_split_by_event P A G
    _ ≤ P (A ∩ G) + ENNReal.ofReal
        ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
      rw [hcomplement]
      calc
        P (A ∩ G) + P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω)) ∧
          ((taggedHittingTime (e ω) (V ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (V ω)) ∧
          taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
            taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} =
            P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
              taggedKillingHeight (e ω) (s ω) (U ω)) ∧
            ((taggedHittingTime (e ω) (V ω) ε : EReal) <
              taggedKillingHeight (e ω) (s ω) (V ω)) ∧
            taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
              taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)} +
              P (A ∩ G) := add_comm _ _
        _ ≤ ENNReal.ofReal ((ε : ℝ) ^
              (2 * lambdaLower ⟨p, hp0, hp1⟩)) + P (A ∩ G) :=
          add_le_add_left hEqualBound (P (A ∩ G))
        _ = P (A ∩ G) + ENNReal.ofReal
              ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := add_comm _ _

/-- A second moment estimate on the distinct-cell branch combines with the equal-cell estimate
to give the full two-tag bound for thresholds at most one. -/
theorem twoTag_total_bound_small_epsilon_of_distinct_branch_bound
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P) (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (ε : Set.Ioi (0 : ℝ)) (hε : (ε : ℝ) ≤ 1)
    (hInt : Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P)
    (hMoment : (∫ ω, (if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
      (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩))
    (K : ℝ) (hK : 0 ≤ K)
    (hBranch : P ({ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω))} ∩
        {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
          taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}) ≤
      ENNReal.ofReal (K * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩))) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) ∧
      ((taggedHittingTime (e ω) (V ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V ω))} ≤
      ENNReal.ofReal ((K + 1) * (ε : ℝ) ^
        (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  have hsplit := twoTag_split_event_small_epsilon P p hp0 hp1 e s U V
    he_meas hs_meas he hU hV hUV hUVind h156 h163 ε hε hInt hMoment
  have hpow : 0 ≤ (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩) :=
    Real.rpow_nonneg ε.2.le _
  calc
    _ ≤ P ({ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω))} ∩
        {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
          taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}) +
        ENNReal.ofReal ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := hsplit
    _ ≤ ENNReal.ofReal (K * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) +
        ENNReal.ofReal ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) :=
      add_le_add hBranch le_rfl
    _ = ENNReal.ofReal ((K + 1) * (ε : ℝ) ^
          (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
      rw [← ENNReal.ofReal_add] <;> try positivity
      congr 1
      ring

/-- Uniform distinct-branch bounds on `(0,1]` imply the full two-tag estimate, since larger
thresholds are controlled by the probability bound alone. -/
theorem twoTag_total_bound_of_small_distinct_branch_bounds
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs_meas : AEMeasurable s P) (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet)
    (K : ℝ) (hK : 0 ≤ K)
    (hInt : ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 → Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P)
    (hMoment : ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
      (∫ ω, (if ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
        (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩))
    (hBranch : ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
      P ({ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω)) ∧
          ((taggedHittingTime (e ω) (V ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (V ω))} ∩
          {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
            taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}) ≤
        ENNReal.ofReal (K * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩))) :
    ∀ ε : Set.Ioi (0 : ℝ),
      P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω))} ≤
        ENNReal.ofReal ((K + 1) * (ε : ℝ) ^
          (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  intro ε
  by_cases hε : (ε : ℝ) ≤ 1
  · exact twoTag_total_bound_small_epsilon_of_distinct_branch_bound P p hp0 hp1 e s U V
      he_meas hs_meas he hU hV hUV hUVind h156 h163 ε hε (hInt ε hε) (hMoment ε hε)
      K hK (hBranch ε hε)
  · have hlarge : 1 ≤ (ε : ℝ) := le_of_not_ge hε
    have hprob := twoTag_estimate_large_epsilon P p hp0 hp1 e s U V ε hlarge
    have hpow : 0 ≤ (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩) :=
      Real.rpow_nonneg ε.2.le _
    apply le_trans hprob
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hK hpow]

/-- Conditional T155: the two-point upper bound from the approved open-gate inputs. -/
theorem prop_two_point_function_estimates_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω))
      (fun ω => ((fun t => e ω t), s ω)) P)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h126 : GateStatements.taggedXi_compensation.{u})
    (h128 : GateStatements.excursion_strong_branching.{u})
    (h153 : GateStatements.prop_estimate_killing.{u})
    (h154 : GateStatements.prop_first_moment_estimate.{u})
    (h156 : GateStatements.survival_measurableSet)
    (h163 : GateStatements.hittingCell_measurableSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Set.Ioi (0 : ℝ),
      P {ω |
        ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω))} ≤
        ENNReal.ofReal (C * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  -- The prescribed row includes T120. T126 already integrates the marked atoms.
  have _ := @h120
  obtain ⟨hUind, _hVind⟩ := twoTag_indep_state hUVind
  have hfirstU := h154 P p hp0 hp1 e s U he_meas he hs hes hU hUind 1 (by norm_num)
  have hIntU : ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 → Integrable (fun ω => if
      ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) P :=
    fun ε _ => by simpa only [Real.rpow_one] using hfirstU.1 ε
  obtain ⟨_c₁, _hc₁, _hlowerU, hupperU⟩ := hfirstU.2
  have hLamPos : 0 < lambdaLower ⟨p, hp0, hp1⟩ :=
    (lambdaLower_spec ⟨p, hp0, hp1⟩).1.1
  have hMomentU : ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
      (∫ ω, (if ((taggedHittingTime (e ω) (U ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (U ω)) then
        taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) else 0) ∂P) ≤
        (ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩) := by
    intro ε _
    simpa only [Real.rpow_one] using hupperU (by linarith) ε
  have hDistinctBranch : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : Set.Ioi (0 : ℝ), (ε : ℝ) ≤ 1 →
      P ({ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (U ω)) ∧
          ((taggedHittingTime (e ω) (V ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (V ω))} ∩
          {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
            taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}) ≤
        ENNReal.ofReal (K * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
    obtain ⟨U', V', hUm, hVm, hUeq, hVeq, hU', hV', hUV', hind'⟩ :=
      exists_measurable_twoTag_versions U V hU hV hUV hUVind
    let l := lambdaLower ⟨p, hp0, hp1⟩
    let M := ∫⁻ ω, splitWeight l (splitLengths (e ω) (U' ω) (V' ω)) ∂P
    have hM : M < ⊤ := t155_inverse_moment P p hp0 hp1 e s U' V' he_meas he hs hes
      hU' hV' hUV' hind' h119 h126
    refine ⟨M.toReal, ENNReal.toReal_nonneg, ?_⟩
    intro ε _
    have H := t155_distinct_bound P p hp0 hp1 e s U' V' he_meas he hs hes
      hU' hV' hUV' hind' h128 h153 h156 hUm hVm ε
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM.ne, mul_comm]
    refine le_trans (measure_mono_ae ?_) H
    filter_upwards [hUeq, hVeq] with ω hu hv
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hu, hv, imp_self]
  obtain ⟨K, hK, hBranch⟩ := hDistinctBranch
  refine ⟨K + 1, by linarith, ?_⟩
  exact twoTag_total_bound_of_small_distinct_branch_bounds P p hp0 hp1 e s U V
    he_meas hs.aemeasurable he hU hV hUV hUVind
    h156 h163 K hK hIntU hMomentU hBranch

end LISPowerLaw.Proofs.TwoTagBranching

end
