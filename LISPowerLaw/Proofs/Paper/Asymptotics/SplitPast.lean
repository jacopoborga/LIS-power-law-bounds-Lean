module

public import LISPowerLaw.Proofs.TwoTagBranching.T155JointLaw
public import LISPowerLaw.Proofs.ChildLaw.T175FirstCandidate
public import LISPowerLaw.Proofs.Branching.Observations

/-!
Test all killing jumps through the separating height, including a jump at
separation. Read the height of each signed minimum from the truncated path
and both lengths from the rational endpoint observations. Finally pass from
deterministic cuts to the stopped event.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching ChildLaw
open scoped unitInterval ENNReal NNReal

/-- No discarded jump up to and including height a. -/
def safeThrough (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (a : ℝ) : Prop :=
  ¬ ∃ r ∈ branchingHeights f s Sign.minus, r ≤ a ∧
    taggedFragmentLength f t r < taggedFragmentLengthLeft f t r - taggedFragmentLength f t r

def liveSplit (f : C(I, ℝ)) (s : ℕ → Sign) (u v : I) : Prop :=
  twoTagSeparatingGuard f u v ∧ 0 < twoTagIntervalMinimum f u v ∧ (∀ t, 0 ≤ f t) ∧
    safeThrough f s u (twoTagIntervalMinimum f u v) ∧
    safeThrough f s v (twoTagIntervalMinimum f u v)

theorem barrier_eq_minimum {f : C(I, ℝ)} {u v : I}
    (hg : twoTagSeparatingGuard f u v) (ha : 0 < twoTagIntervalMinimum f u v) :
    twoTagStoppedBarrier f u v = (twoTagIntervalMinimum f u v : EReal) := by
  unfold twoTagSeparatingGuard at hg
  rw [max_eq_right ha.le] at hg
  exact (twoTagStoppedBarrier_separates_at_positive_minimum f u v hg ha).1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
  (U V : Ω → I)

private theorem measurable_minimum_test (h : Set.Ici (0 : ℝ)) (r : Ω → EReal)
    (hr : Measurable[branchingPast e s (t155PairTags U V) h] r) :
    ∃ B : Set Ω, MeasurableSet[branchingPast e s (t155PairTags U V) h] B ∧
    ∀ ω, twoTagSeparatingGuard (e ω) (U ω) (V ω) →
      0 < twoTagIntervalMinimum (e ω) (U ω) (V ω) →
      twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) →
      ∀ x : ℝ, r ω = x → (ω ∈ B ↔ x ≤ twoTagIntervalMinimum (e ω) (U ω) (V ω)) := by
  let τ := fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)
  let D := fun q : Set.Ici (0 : ℚ) =>
    {ω | τ ω ≤ (h : EReal) ∧ τ ω < (((q : ℚ) : ℝ) : EReal)} ∩
      {ω | (((q : ℚ) : ℝ) : EReal) < r ω}
  refine ⟨(⋃ q, D q)ᶜ, (MeasurableSet.iUnion fun q =>
    (measurableSet_t155StoppedBarrier_lt_probe_inter_le e s U V h h.2 q).inter
      (measurableSet_lt measurable_const hr)).compl, ?_⟩
  intro ω hg ha hτ x hx
  have heq : τ ω = _ := barrier_eq_minimum hg ha
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · intro hn
    by_contra! hlt
    obtain ⟨q, hq, hqx⟩ := exists_rat_btwn hlt
    have hq0 : 0 ≤ q := by exact_mod_cast (ha.trans hq).le
    exact hn ⟨⟨q, hq0⟩, ⟨hτ, heq.trans_lt (EReal.coe_lt_coe_iff.mpr hq)⟩,
      (EReal.coe_lt_coe_iff.mpr hqx).trans_eq hx.symm⟩
  · rintro hle ⟨q, ⟨_, hq⟩, hqr⟩
    exact (lt_irrefl (τ ω)) (hq.trans_le ((lt_of_lt_of_eq hqr hx).le.trans
      ((EReal.coe_le_coe_iff.mpr hle).trans heq.ge)))

private theorem measurable_safe_test {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I) (h : Set.Ici (0 : ℝ)) (i : Fin 2) :
    ∃ B : Set Ω, MeasurableSet[branchingPast e s (t155PairTags U V) h] B ∧
    ∀ ω, twoTagSeparatingGuard (e ω) (U ω) (V ω) →
      0 < twoTagIntervalMinimum (e ω) (U ω) (V ω) →
      twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) →
      (∀ t, 0 ≤ e ω t) → t155PairTags U V i ω ∈ Set.Ioo (0 : I) 1 →
      (ω ∈ B ↔ safeThrough (e ω) (s ω) (t155PairTags U V i ω)
        (twoTagIntervalMinimum (e ω) (U ω) (V ω))) := by
  let T := t155PairTags U V
  let F := branchingPast e s T h
  let H := fun j ω => ratIntervalMinimumValue j
    ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩
  let L := fun j ω => ⨅ q : Set.Ici (0 : ℚ), if (((q : ℚ) : ℝ) : EReal) < H j ω then
    (taggedFragmentLength (e ω) (T i ω) (min ((q : ℚ) : ℝ) (h : ℝ)) : EReal) else 1
  let R := fun j ω => ⨆ q : Set.Ici (0 : ℚ), if H j ω < (((q : ℚ) : ℝ) : EReal) then
    (taggedFragmentLength (e ω) (T i ω) (min ((q : ℚ) : ℝ) (h : ℝ)) : EReal) else 0
  choose C hC htest using fun j => measurable_minimum_test e s U V h (H j)
    (branchingPast_ratIntervalInfimum_measurable e s T h j)
  let D := fun j => {ω | (branchingPastState e s T h ω).2.1 j Sign.minus} ∩
    (C j ∩ {ω | (R j ω).toReal < (L j ω).toReal - (R j ω).toReal})
  have hm (j : ℕ) : MeasurableSet[F] (D j) := by
    have hl : Measurable[F] (L j) := branchingPast_leftLengthObservable_measurable e s T h j i
    have hr : Measurable[F] (R j) := branchingPast_rightLengthObservable_measurable e s T h j i
    exact (branchingPast_minSignObservation_event_measurable e s T h j Sign.minus).inter
      ((hC j).inter (measurableSet_lt hr.ereal_toReal (hl.ereal_toReal.sub hr.ereal_toReal)))
  refine ⟨(⋃ j, D j)ᶜ, (MeasurableSet.iUnion hm).compl, ?_⟩
  intro ω hg ha hτ hf ht
  have aux (j : ℕ) (m : I) (hj : IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m)
      (hb : e ω m ≤ h) :
      (ω ∈ C j ∧ (R j ω).toReal < (L j ω).toReal - (R j ω).toReal) ↔
      e ω m ≤ twoTagIntervalMinimum (e ω) (U ω) (V ω) ∧
      taggedFragmentLength (e ω) (T i ω) (e ω m) <
        taggedFragmentLengthLeft (e ω) (T i ω) (e ω m) -
          taggedFragmentLength (e ω) (T i ω) (e ω m) := by
    have hl : L j ω = ↑(taggedFragmentLengthLeft (e ω) (T i ω) (e ω m)) :=
      branchingPast_leftLengthObservable_value e T h j i ω m hj hb (hf m) ht hf
    have hr : R j ω = ↑(taggedFragmentLength (e ω) (T i ω) (e ω m)) :=
      branchingPast_rightLengthObservable_value e T h j i ω m hj hb (hf m)
    rw [htest j ω hg ha hτ _ (ratIntervalMinimumValue_truncation_eq hj hb),
      hl, hr, EReal.toReal_coe, EReal.toReal_coe]
  rw [Set.mem_compl_iff, Set.mem_iUnion, safeThrough]
  apply not_congr
  constructor
  · rintro ⟨j, ⟨m, hm, hj, hb, hs⟩, hd⟩
    exact ⟨_, ⟨m, hm, hs, rfl⟩, (aux j m hj hb).mp hd⟩
  · rintro ⟨_, ⟨m, hm, hs, rfl⟩, hd⟩
    obtain ⟨j, hj, hjl, hjm⟩ := hs
    have hb := hd.1.trans (EReal.coe_le_coe_iff.mp ((barrier_eq_minimum hg ha).symm.trans_le hτ))
    exact ⟨j, ⟨m, hm, hj, hb, ⟨j, hj, hjl, hjm⟩⟩, (aux j m hj hb).mpr hd⟩

theorem measurable_liveSplit_cut (h : Set.Ici (0 : ℝ)) :
    MeasurableSet[branchingPast e s (t155PairTags U V) h]
      ({ω | liveSplit (e ω) (s ω) (U ω) (V ω)} ∩
        {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)}) := by
  obtain ⟨B, hB, hb⟩ := measurable_safe_test e s U V h 0
  obtain ⟨C, hC, hc⟩ := measurable_safe_test e s U V h 1
  have hm := (measurableSet_t155GoodBranch_inter_stoppedCut e s U V h).inter
    ((branchingPast_pathNonnegative_measurable e s (t155PairTags U V) h).inter (hB.inter hC))
  convert hm using 1
  ext ω
  constructor
  · rintro ⟨⟨hg, ha, hf, hu, hv⟩, hτ⟩
    exact ⟨⟨hg, ha, hτ⟩, hf, (hb ω hg ha hτ hf hg.1).mpr hu,
      (hc ω hg ha hτ hf hg.2.1).mpr hv⟩
  · rintro ⟨⟨hg, ha, hτ⟩, hf, hu, hv⟩
    exact ⟨⟨hg, ha, hf, (hb ω hg ha hτ hf hg.1).mp hu,
      (hc ω hg ha hτ hf hg.2.1).mp hv⟩, hτ⟩

theorem measurable_liveSplit (he : Measurable e) (hs : Measurable s)
    (hU : Measurable U) (hV : Measurable V) :
    MeasurableSet {ω | liveSplit (e ω) (s ω) (U ω) (V ω)} := by
  let A := {ω | liveSplit (e ω) (s ω) (U ω) (V ω)}
  let τ := fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)
  have heq : A = ⋃ n : ℕ, A ∩ {ω | τ ω ≤ ((n : ℝ) : EReal)} := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (twoTagIntervalMinimum (e ω) (U ω) (V ω))
      exact ⟨n, h, (barrier_eq_minimum h.1 h.2.1).trans_le (EReal.coe_le_coe_iff.mpr hn.le)⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  change MeasurableSet A
  rw [heq]
  refine MeasurableSet.iUnion fun n => ?_
  have hT : Measurable (fun ω i => t155PairTags U V i ω) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact hU
    · exact hV
  have hp := (Branching.meas_past (k := 2) n).comp ((he.prodMk hT).prodMk hs)
  exact (Measurable.comap_le hp) _ (measurable_liveSplit_cut e s U V ⟨n, Nat.cast_nonneg n⟩)

end LISPowerLaw.Proofs.Paper.Asymptotics

end
