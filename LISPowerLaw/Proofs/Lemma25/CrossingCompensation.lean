module

public import LISPowerLaw.Proofs.Lemma25.PotentialConvolution

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal


open LISPowerLaw.Proofs.Subordinator LISPowerLaw.Proofs.PoissonTime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {x y : ℝ}

private noncomputable def markSum (m : Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) : ℝ :=
  (∫⁻ z, ENNReal.ofReal (z.2 : ℝ) ∂m).toReal

private theorem measurable_markSum : Measurable markSum :=
  ENNReal.measurable_toReal.comp (Measure.measurable_lintegral (by fun_prop))

private noncomputable def beforeJump (m : Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) (t : ℝ≥0) :=
  markSum (m.restrict {w | w.1 < t})

private theorem measurable_beforeJump :
    Measurable (Function.uncurry beforeJump) := by
  let z : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  exact measurable_markSum.comp (measurable_restrict_strictPast.comp
    ((measurable_snd.prodMk (measurable_const (a := z))).prodMk measurable_fst))

/-- Restricting the pre-jump state to the closed interval is essential when
the potential has an atom at the level. -/
private noncomputable def crossingTest (x y : ℝ)
    (p : (ℝ≥0 × Set.Ioi (0 : ℝ)) × Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) : ℝ≥0∞ :=
  if markSum p.2 ∈ Set.Icc 0 x ∧ x + y - markSum p.2 < (p.1.2 : ℝ) then 1 else 0

private theorem measurable_crossingTest (x y : ℝ) : Measurable (crossingTest x y) := by
  have hm := measurable_markSum
  apply Measurable.ite
  · exact ((hm.comp measurable_snd) measurableSet_Icc).inter
      (measurableSet_lt (measurable_const.sub (hm.comp measurable_snd))
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)))
  · exact measurable_const
  · exact measurable_const

private theorem count_crossing [SigmaFinite ν] (hX : IsSubordinatorLM X P ν)
    (hx : 0 < x) (hy : 0 ≤ y) :
    ∀ᵐ ω ∂P, LISPowerLaw.firstPassageTime (fun s => X s ω) x ≠ ⊤ →
      x + y < X (LISPowerLaw.firstPassageTime (fun s => X s ω) x).toNNReal ω →
      1 ≤ ∫⁻ z, crossingTest x y (z, (pathJumpMeasure (fun t => X t ω)).restrict
        {w | w.1 < z.1}) ∂pathJumpMeasure (fun t => X t ω) := by
  filter_upwards [hX.2.1, ae_subordinator_strictPast_jump_mass_eq_leftLim P X ν hX]
    with ω hp hpre hf ho
  obtain ⟨j, hj, hcut⟩ := firstPassage_overshoot_is_jump_measure_atom X ω x y hx hy
    hp.1 hp.2.1 hf ho
  let f := fun t => X t ω
  let N := pathJumpMeasure f
  have h0 : 0 ≤ Function.leftLim f j.1 := by
    rw [← hp.1]
    exact hp.2.1.le_leftLim j.2.1
  have hle : Function.leftLim f j.1 ≤ x := by
    rw [hj]
    exact firstPassage_leftLimit_le_level_of_finite X ω x hx.le hp.1 hp.2.1 hf
  have hsum : markSum (N.restrict {w | w.1 < j.1}) = Function.leftLim f j.1 := by
    exact (congrArg ENNReal.toReal (hpre j.1 j.2.1)).trans (ENNReal.toReal_ofReal h0)
  have hdirac : Measure.dirac (pathJumpAtom f j) ≤ N :=
    Measure.le_sum (fun k => Measure.dirac (pathJumpAtom f k)) j
  let g (z : ℝ≥0 × Set.Ioi (0 : ℝ)) := crossingTest x y (z, N.restrict {w | w.1 < z.1})
  calc
    1 = g (pathJumpAtom f j) := by
      unfold g crossingTest
      change 1 = if markSum (N.restrict {w | w.1 < j.1}) ∈ Set.Icc 0 x ∧
        x + y - markSum (N.restrict {w | w.1 < j.1}) < (pathJumpAtom f j).2.1 then 1 else 0
      rw [hsum]
      rw [← hj] at hcut
      exact (ite_eq_left ⟨⟨h0, hle⟩, hcut⟩).symm
    _ = ∫⁻ z, g z ∂Measure.dirac (pathJumpAtom f j) := (lintegral_dirac _ _).symm
    _ ≤ ∫⁻ z, g z ∂N := lintegral_mono' hdirac le_rfl

private theorem beforeJump_eq_state [SigmaFinite ν] (hX : IsSubordinatorLM X P ν)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, beforeJump (pathJumpMeasure (fun s => X s ω)) t = X t ω := by
  obtain ⟨hN, hm⟩ := pathJumpMeasure_isLaplacePRM hX
  filter_upwards [hX.2.1, ae_eq_jumpSum hX,
    LISPowerLaw.Proofs.PoissonTime.IsLaplacePRM.ae_lintegral_size_time_singleton_zero
      hN hm t] with ω hp hsum hz
  have ht := hsum t
  have hsplit : {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t} =
      {z | z.1 < t} ∪ {z | z.1 = t} := by ext z; exact (le_iff_lt_or_eq : z.1 ≤ t ↔ z.1 < t ∨ z.1 = t)
  have hdis : Disjoint {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 < t} {z | z.1 = t} :=
    Set.disjoint_left.mpr fun z h h' => (ne_of_lt (show z.1 < t from h)) h'
  rw [hsplit, lintegral_union (measurableSet_eq_fun measurable_fst measurable_const) hdis,
    hz, add_zero] at ht
  have h0 : 0 ≤ X t ω := by rw [← hp.1]; exact hp.2.1 bot_le
  exact (congrArg ENNReal.toReal ht.symm).trans (ENNReal.toReal_ofReal h0)

private theorem crossingTest_intensity [SigmaFinite ν] (x y : ℝ)
    (m : Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) :
    (∫⁻ z, crossingTest x y (z, m.restrict {w | w.1 < z.1}) ∂(lebesgueNNRealM.prod ν)) =
    ∫⁻ t, (Set.Icc (0 : ℝ) x).indicator
      (fun u => ν {z | x + y - u < (z : ℝ)}) (beforeJump m t) ∂lebesgueNNRealM := by
  have hm : Measurable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      crossingTest x y (z, m.restrict {w | w.1 < z.1})) :=
    (measurable_crossingTest x y).comp (measurable_id.prodMk
      (measurable_restrict_strictPast.comp (measurable_id.prodMk measurable_const)))
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro t
  change (∫⁻ z, (if beforeJump m t ∈ Set.Icc 0 x ∧
    x + y - beforeJump m t < (z : ℝ) then (1 : ℝ≥0∞) else 0) ∂ν) = _
  by_cases h : beforeJump m t ∈ Set.Icc 0 x
  · simp only [h, true_and, Set.indicator_of_mem]
    exact lintegral_indicator_one (measurableSet_lt measurable_const measurable_subtypeVal)
  · simp [h]

/-- The common potential is the pushforward of probability times Lebesgue
measure by the strict-past state. At each fixed time the jump size vanishes
almost surely, so this gives the usual state occupation measure. -/
theorem exists_overshoot_potential [SigmaFinite ν] (hX : IsSubordinatorLM X P ν) :
    ∃ U : Measure ℝ,
      (∀ r : ℝ, U (Set.Icc r (r+1)) =
        ∫⁻ t, P {ω | X t ω ∈ Set.Icc r (r+1)} ∂lebesgueNNRealM) ∧
      ∀ x y : ℝ, 0 < x → 0 ≤ y → ∀ A : Set Ω, NullMeasurableSet A P →
        (∀ᵐ ω ∂P, ω ∈ A →
          LISPowerLaw.firstPassageTime (fun s => X s ω) x ≠ ⊤ ∧
          x + y < X (LISPowerLaw.firstPassageTime (fun s => X s ω) x).toNNReal ω) →
        P A ≤ ∫⁻ u in Set.Icc (0 : ℝ) x, ν {z | x + y - u < (z : ℝ)} ∂U := by
  have := hX.1
  let N (ω : Ω) := pathJumpMeasure (fun s => X s ω)
  have hN := (pathJumpMeasure_isLaplacePRM hX).1
  have hm : AEMeasurable N P := (pathJumpMeasure_isLaplacePRM hX).2
  let W (p : Ω × ℝ≥0) := beforeJump (hm.mk N p.1) p.2
  have hW : Measurable W :=
    measurable_beforeJump.comp ((hm.measurable_mk.comp measurable_fst).prodMk measurable_snd)
  let U := (P.prod lebesgueNNRealM).map W
  refine ⟨U, ?_, ?_⟩
  · intro r
    unfold U
    rw [Measure.map_apply hW measurableSet_Icc,
      Measure.prod_apply_symm (hW measurableSet_Icc)]
    apply lintegral_congr
    intro t
    apply measure_congr
    filter_upwards [hm.ae_eq_mk, beforeJump_eq_state hX t] with ω hω ht
    change beforeJump (hm.mk N ω) t ∈ Set.Icc r (r+1) ↔ X t ω ∈ Set.Icc r (r+1)
    rw [← hω]
    exact iff_of_eq (congrArg (fun u => u ∈ Set.Icc r (r+1)) ht)
  · intro x y hx hy A hA hpass
    have hcount := count_crossing hX hx hy
    have hbound := measure_event_le_predictable_compensator_ae hN hm
      (crossingTest x y) (measurable_crossingTest x y) A hA (by
        filter_upwards [hpass, hcount] with ω hp hc ha
        exact hc (hp ha).1 (hp ha).2)
    let g (u : ℝ) := ν {z | x + y - u < (z : ℝ)}
    have hgm : Monotone g := by
      intro u v huv
      exact strict_mark_tail_antitone ν (fun z => (z : ℝ)) (sub_le_sub_left huv _)
    let G := (Set.Icc 0 x).indicator g
    have hG : Measurable G := hgm.measurable.indicator measurableSet_Icc
    refine hbound.trans_eq ?_
    rw [← lintegral_indicator measurableSet_Icc]
    change _ = ∫⁻ u, G u ∂(P.prod lebesgueNNRealM).map W
    rw [lintegral_map hG hW, lintegral_prod (fun p => G (W p)) (hG.comp hW).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hm.ae_eq_mk] with ω hω
    simp only [W, ← hω]
    exact crossingTest_intensity x y (N ω)

end LISPowerLaw.Proofs.Lemma25

end
