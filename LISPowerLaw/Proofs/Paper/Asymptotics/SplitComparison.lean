module

public import LISPowerLaw.Proofs.Paper.Asymptotics.ChildLimit
public import LISPowerLaw.Proofs.Paper.Asymptotics.LiveLaw
public import LISPowerLaw.Frozen.T155_prop_two_point_function_estimates
public import LISPowerLaw.Proofs.ExcursionRegularity.Split

/-!
Sandwich joint survival between the live child event and that event plus
the equal-cell term. On distinct hitting cells both hits are weakly after
the split. In the other direction a surviving child suffices even if the
original hit was earlier. This removes the cutoff from the stopped law.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching
open scoped unitInterval ENNReal NNReal

def survives (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)) : Prop :=
  (taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t

noncomputable def pairProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I) (ε : Set.Ioi (0 : ℝ)) : ℝ≥0∞ :=
  P {ω | survives (e ω) (s ω) (U ω) ε ∧ survives (e ω) (s ω) (V ω) ε}

theorem safeThrough_of_survival {f : C(I, ℝ)} {s : ℕ → Sign} {u : I}
    {a : ℝ} {ε : Set.Ioi (0 : ℝ)} (ha : a ≤ taggedHittingTime f u ε)
    (hs : survives f s u ε) : safeThrough f s u a := by
  rintro ⟨r, hr, hle, hdrop⟩
  have hk : taggedKillingHeight f s u ≤ (r : EReal) := iInf₂_le _ ⟨hr, hdrop⟩
  exact (not_lt_of_ge (hk.trans (EReal.coe_le_coe_iff.mpr (hle.trans ha)))) hs

private theorem pass_of_survival (A : ChildTest)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (a : ℝ) (ε : Set.Ioi (0 : ℝ))
    (ht : t ∈ excursionFragment f a) (ha : a ≤ taggedHittingTime f t ε)
    (hs : (taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t) :
    0 < taggedFragmentLength f t a ∧
    childSurvives A ε (taggedFragmentLength f t a) (projectChild (childAt f s t a)) := by
  have hn : (taggedCell f t a).Nonempty := ⟨t, mem_connectedComponentIn ht⟩
  have hlt := taggedCell_endpoint_length_pos_of_nonempty f t a hn
  obtain ⟨g, w, δ, hg, hw, hδ, hsurv⟩ := t155_survive_child f s t a hlt
    (taggedCell_eq_Ioo_endpoints f t a hn) ε ha hs
  refine ⟨ENNReal.toReal_pos (FragmentCells.volume_taggedCell_pos ht).ne' (measure_ne_top _ _), ?_⟩
  unfold childAt
  rw [dite_eq_left hlt]
  simp only [childSurvives, projectChild, cellChild, ← hg, ← hw, ← hδ, Set.projIcc_val]
  exact (htrace g _ w δ).mpr hsurv

theorem bothChildren_mem (A : ChildTest)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (f : C(I, ℝ)) (s : ℕ → Sign) (u v : I) (ε : Set.Ioi (0 : ℝ))
    (hg : twoTagSeparatingGuard f u v ∧ 0 < twoTagIntervalMinimum f u v)
    (hs : (taggedHittingTime f u ε : EReal) < taggedKillingHeight f s u ∧
      (taggedHittingTime f v ε : EReal) < taggedKillingHeight f s v)
    (hne : taggedCell f u (taggedHittingTime f u ε) ≠
      taggedCell f v (taggedHittingTime f v ε)) :
    safeThrough f s u (twoTagIntervalMinimum f u v) ∧
      safeThrough f s v (twoTagIntervalMinimum f u v) ∧
      (splitLengths f u v, childPair f s u v) ∈ bothChildren A ε := by
  obtain ⟨ha, hu, hv, _, hpre⟩ := t155_split_facts f u v hg.1 hg.2
  obtain ⟨h₁, h₂⟩ := t155_hit_after_split f u v _ hpre ε hne
  refine ⟨safeThrough_of_survival h₁ hs.1, safeThrough_of_survival h₂ hs.2, ?_⟩
  have hp := pass_of_survival A htrace f s u _ ε hu h₁ hs.1
  have hq := pass_of_survival A htrace f s v _ ε hv h₂ hs.2
  simp only [splitLengths, childPair, ha]
  exact ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩

theorem pair_of_bothChildren (A : ChildTest)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (f : C(I, ℝ)) (s : ℕ → Sign) (u v : I) (ε : Set.Ioi (0 : ℝ))
    (hf : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hreg : IsRegularPoint f u ∧ IsRegularPoint f v)
    (hg : liveSplit f s u v)
    (h : (splitLengths f u v, childPair f s u v) ∈ bothChildren A ε) :
    survives f s u ε ∧ survives f s v ε := by
  obtain ⟨ha, hu, hv, _, _⟩ := t155_split_facts f u v hg.1 hg.2.1
  simp only [bothChildren, Set.mem_ofPred_eq, splitLengths, childPair, ha] at h
  exact ⟨parent_of_child A htrace f s u _ ε hf hreg.1 hg.2.1 hu hg.2.2.2.1 h.2.1,
    parent_of_child A htrace f s v _ ε hf hreg.2 hg.2.1 hv hg.2.2.2.2 h.2.2⟩

theorem split_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (A : ChildTest)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (ε : Set.Ioi (0 : ℝ)) :
    let B := {ω | liveSplit (e ω) (s ω) (U ω) (V ω) ∧
      (splitLengths (e ω) (U ω) (V ω), childPair (e ω) (s ω) (U ω) (V ω)) ∈ bothChildren A ε}
    P B ≤ pairProb P e s U V ε ∧ pairProb P e s U V ε ≤
      P B + ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) := by
  intro B
  constructor
  · apply measure_mono_ae
    filter_upwards [Regularity.ae_localMin_strict_distinct he_meas he,
      ae_twoTag_regular_points e s U V he_meas hs.aemeasurable he hU hV hUVind] with ω hf hr
    exact fun hw => pair_of_bothChildren A htrace _ _ _ _ ε hf hr hw.1 hw.2
  · let E := {ω | survives (e ω) (s ω) (U ω) ε ∧ survives (e ω) (s ω) (V ω) ε ∧
      taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
      taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}
    have hE : P E ≤ ENNReal.ofReal ((ε : ℝ) ^ (1 + lambdaLower ⟨p, hp0, hp1⟩)) := by
      obtain ⟨hi, _, _, _, hm⟩ := Gates.W2.prop_first_moment_estimate P p hp0 hp1 e s U
        he_meas he hs hes hU (twoTag_indep_state hUVind).1 1 zero_le_one
      have hl := (lambdaLower_spec ⟨p, hp0, hp1⟩).choose.1
      exact twoTag_equal_cell_survival_bound P p hp0 hp1 e s U V he_meas hs.aemeasurable
        he hU hV hUV hUVind Gates.W2.survival_measurableSet Gates.W2.hittingCell_measurableSet
        ε (by simpa using hi ε) (by simpa using hm (by linarith) ε)
    refine le_trans ?_ ((measure_union_le B E).trans (add_le_add le_rfl hE))
    apply measure_mono_ae
    filter_upwards [ae_t155_good_branch P e s U V he_meas he hs.aemeasurable hU hV hUV hUVind,
      ExcursionRegularity.ae_pos_interior e he_meas he,
      ExcursionRegularity.ae_excursion_endpoints_zero e he] with ω hg hp hz
    rintro ⟨hu, hv⟩
    by_cases heq : taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) =
        taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)
    · exact Or.inr ⟨hu, hv, heq⟩
    obtain ⟨hsu, hsv, hpair⟩ := bothChildren_mem A htrace _ _ _ _ ε hg ⟨hu, hv⟩ heq
    refine Or.inl ⟨⟨hg.1, hg.2, ?_, hsu, hsv⟩, hpair⟩
    intro x
    rcases eq_or_lt_of_le (show (0 : I) ≤ x from bot_le) with hx|hx
    · exact (hx ▸ hz.1.symm).le
    rcases eq_or_lt_of_le (show x ≤ (1 : I) from le_top) with hy|hy
    · rw [hy, hz.2]
    exact (hp x hx hy).le

end LISPowerLaw.Proofs.Paper.Asymptotics

end
