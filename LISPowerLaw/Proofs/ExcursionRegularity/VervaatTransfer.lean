module

public import LISPowerLaw.Proofs.ExcursionRegularity.Split
public import LISPowerLaw.Proofs.ExcursionRegularity.SplitRotation
public import LISPowerLaw.Proofs.ExcursionRegularity.GaussianFiniteDimensional
public import LISPowerLaw.Proofs.BridgeLaw.BridgeCyclicKernel
public import LISPowerLaw.Proofs.BridgeDecomp.RandomShift

/-! Transfer of measurable path properties through equality in law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open LISPowerLaw.Proofs.BridgeLaw LISPowerLaw.Proofs.Regularity
open WithLp
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

/-- The countable split event restricted to interval argmins lying in the interior and above the
right endpoint. The endpoint-drop hypothesis makes it accessible to the bridge split estimate. -/
def rationalIntervalArgminDropSplitUnequal (f : C(I, ℝ)) (p q : ℚ) : Prop :=
  if hv : 0 < p ∧ p < q ∧ q < 1 then
    let a := excursionRationalUnitPoint p (by exact_mod_cast hv.1.le)
      (by exact_mod_cast (le_trans hv.2.1.le hv.2.2.le))
    let b := excursionRationalUnitPoint q
      (by exact_mod_cast (le_trans hv.1.le hv.2.1.le))
      (by exact_mod_cast hv.2.2.le)
    let m := affineIntervalFirstArgmin f a b
    if hm : a < m ∧ m < b ∧ f 1 < f m then
      (rationalIntervalSplitDurations f a b).1 ≠
        (rationalIntervalSplitDurations f a b).2
    else True
  else True

/-- The countable endpoint-drop split event in path space. -/
def HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop (f : C(I, ℝ)) : Prop :=
  ∀ p q : ℚ, rationalIntervalArgminDropSplitUnequal f p q

/-- The endpoint-drop rational interval split event is measurable in path space. -/
theorem measurableSet_hasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop :
    MeasurableSet {f : C(I, ℝ) |
      HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop f} := by
  classical
  have hset : {f : C(I, ℝ) |
      HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop f} =
      ⋂ p : ℚ, ⋂ q : ℚ, {f : C(I, ℝ) | rationalIntervalArgminDropSplitUnequal f p q} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter,
      HasNoEqualSplitAtRationalIntervalArgminWhenEndpointDrop]
  rw [hset]
  apply MeasurableSet.iInter
  intro p
  apply MeasurableSet.iInter
  intro q
  by_cases hv : 0 < p ∧ p < q ∧ q < 1
  · let a : I := excursionRationalUnitPoint p (by exact_mod_cast hv.1.le)
      (by exact_mod_cast (le_trans hv.2.1.le hv.2.2.le))
    let b : I := excursionRationalUnitPoint q
      (by exact_mod_cast (le_trans hv.1.le hv.2.1.le))
      (by exact_mod_cast hv.2.2.le)
    let m : C(I, ℝ) → I := fun f => affineIntervalFirstArgmin f a b
    have hm : Measurable m := measurable_affineIntervalFirstArgmin a b
    have hcond : MeasurableSet {f : C(I, ℝ) | a < m f ∧ m f < b ∧ f 1 < f (m f)} := by
      have hmReal : Measurable (fun f : C(I, ℝ) => (m f : ℝ)) :=
        continuous_subtypeVal.measurable.comp hm
      have hEval : Measurable (fun f : C(I, ℝ) => f (m f)) := by
        exact continuous_eval.measurable.comp (measurable_id.prodMk hm)
      have hEnd : Measurable (fun f : C(I, ℝ) => f 1) :=
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable
      have hleft : MeasurableSet {f : C(I, ℝ) | a < m f} :=
        measurableSet_lt measurable_const hm
      have hright : MeasurableSet {f : C(I, ℝ) | m f < b} :=
        measurableSet_lt hm measurable_const
      exact hleft.inter (hright.inter (measurableSet_lt hEnd hEval))
    have hneq : MeasurableSet {f : C(I, ℝ) |
        (rationalIntervalSplitDurations f a b).1 ≠
          (rationalIntervalSplitDurations f a b).2} := by
      exact (measurableSet_rationalIntervalEqualSplit a b).compl
    have hEqSet : {f : C(I, ℝ) | rationalIntervalArgminDropSplitUnequal f p q} =
        {f | ¬ (a < m f ∧ m f < b ∧ f 1 < f (m f))} ∪
          {f | (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2} := by
      ext f
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      simp only [rationalIntervalArgminDropSplitUnequal, hv]
      change (if hc : a < m f ∧ m f < b ∧ f 1 < f (m f) then
          (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2 else True) ↔
        ¬ (a < m f ∧ m f < b ∧ f 1 < f (m f)) ∨
          (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2
      by_cases hh : a < m f ∧ m f < b ∧ f 1 < f (m f)
      · simp [hh]
      · simp [hh]
    rw [hEqSet]
    exact hcond.compl.union hneq
  · have htrivial : {f : C(I, ℝ) | rationalIntervalArgminDropSplitUnequal f p q} =
        Set.univ := by
      ext f
      simp [rationalIntervalArgminDropSplitUnequal, hv]
    rw [htrivial]
    exact MeasurableSet.univ

/-- A rational interval argmin with rational below-level points on both sides contributes an
unequal-split condition. -/
def rationalIntervalArgminSplitUnequalWithBelowSides
    (f : C(I, ℝ)) (u p q v : ℚ) : Prop :=
  if hv : 0 ≤ u ∧ u < p ∧ 0 < p ∧ p < q ∧ q < v ∧ v ≤ 1 then
    let x := excursionRationalUnitPoint u (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact_mod_cast hu0) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hup.le (le_trans hpq.le (le_trans hqv.le hv1)))
    let a := excursionRationalUnitPoint p (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact_mod_cast le_of_lt hp0) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hpq.le (le_trans hqv.le hv1))
    let b := excursionRationalUnitPoint q (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hp0.le hpq.le) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hqv.le hv1)
    let y := excursionRationalUnitPoint v (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hp0.le (le_trans hpq.le hqv.le)) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact_mod_cast hv1)
    let m := affineIntervalFirstArgmin f a b
    if hm : a < m ∧ m < b ∧ f x < f m ∧ f y < f m then
      (rationalIntervalSplitDurations f a b).1 ≠
        (rationalIntervalSplitDurations f a b).2
    else True
  else True

/-- The countable two-sided rational interval split condition. -/
def HasNoEqualSplitAtRationalIntervalArgminWithBelowSides (f : C(I, ℝ)) : Prop :=
  ∀ u p q v : ℚ, rationalIntervalArgminSplitUnequalWithBelowSides f u p q v

/-- The two-sided rational interval split event is measurable in continuous path space. -/
theorem measurableSet_hasNoEqualSplitAtRationalIntervalArgminWithBelowSides :
    MeasurableSet {f : C(I, ℝ) |
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f} := by
  classical
  have hset : {f : C(I, ℝ) |
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f} =
      ⋂ u : ℚ, ⋂ p : ℚ, ⋂ q : ℚ, ⋂ v : ℚ,
        {f : C(I, ℝ) | rationalIntervalArgminSplitUnequalWithBelowSides f u p q v} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter,
      HasNoEqualSplitAtRationalIntervalArgminWithBelowSides]
  rw [hset]
  apply MeasurableSet.iInter
  intro u
  apply MeasurableSet.iInter
  intro p
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro v
  by_cases hv : 0 ≤ u ∧ u < p ∧ 0 < p ∧ p < q ∧ q < v ∧ v ≤ 1
  · let x : I := excursionRationalUnitPoint u (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact_mod_cast hu0) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hup.le (le_trans hpq.le (le_trans hqv.le hv1)))
    let a : I := excursionRationalUnitPoint p (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact_mod_cast le_of_lt hp0) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hpq.le (le_trans hqv.le hv1))
    let b : I := excursionRationalUnitPoint q (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hp0.le hpq.le) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hqv.le hv1)
    let y : I := excursionRationalUnitPoint v (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact le_trans hp0.le (le_trans hpq.le hqv.le)) (by
      rcases hv with ⟨hu0, hup, hp0, hpq, hqv, hv1⟩
      exact_mod_cast hv1)
    let m : C(I, ℝ) → I := fun f => affineIntervalFirstArgmin f a b
    have hm : Measurable m := measurable_affineIntervalFirstArgmin a b
    have hcond : MeasurableSet {f : C(I, ℝ) |
        a < m f ∧ m f < b ∧ f x < f (m f) ∧ f y < f (m f)} := by
      have hmReal : Measurable (fun f : C(I, ℝ) => (m f : ℝ)) :=
        continuous_subtypeVal.measurable.comp hm
      have hEvalM : Measurable (fun f : C(I, ℝ) => f (m f)) :=
        continuous_eval.measurable.comp (measurable_id.prodMk hm)
      have hEvalX : Measurable (fun f : C(I, ℝ) => f x) :=
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable
      have hEvalY : Measurable (fun f : C(I, ℝ) => f y) :=
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable
      exact (measurableSet_lt measurable_const hm).inter
        ((measurableSet_lt hm measurable_const).inter
          ((measurableSet_lt hEvalX hEvalM).inter
            (measurableSet_lt hEvalY hEvalM)))
    have hneq : MeasurableSet {f : C(I, ℝ) |
        (rationalIntervalSplitDurations f a b).1 ≠
          (rationalIntervalSplitDurations f a b).2} :=
      (measurableSet_rationalIntervalEqualSplit a b).compl
    have hEqSet : {f : C(I, ℝ) |
        rationalIntervalArgminSplitUnequalWithBelowSides f u p q v} =
        {f | ¬ (a < m f ∧ m f < b ∧ f x < f (m f) ∧ f y < f (m f))} ∪
          {f | (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2} := by
      ext f
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      unfold rationalIntervalArgminSplitUnequalWithBelowSides
      rw [dite_eq_left hv]
      change (if hc : a < m f ∧ m f < b ∧ f x < f (m f) ∧ f y < f (m f) then
          (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2 else True) ↔
        ¬ (a < m f ∧ m f < b ∧ f x < f (m f) ∧ f y < f (m f)) ∨
          (rationalIntervalSplitDurations f a b).1 ≠
            (rationalIntervalSplitDurations f a b).2
      by_cases hc : a < m f ∧ m f < b ∧ f x < f (m f) ∧ f y < f (m f)
      · simp [hc]
      · simp [hc]
    rw [hEqSet]
    exact hcond.compl.union hneq
  · have htrivial : {f : C(I, ℝ) |
        rationalIntervalArgminSplitUnequalWithBelowSides f u p q v} = Set.univ := by
      ext f
      simp [rationalIntervalArgminSplitUnequalWithBelowSides, hv]
    rw [htrivial]
    exact MeasurableSet.univ

/-- A strict sublevel point can be approximated from its right by a rational strict sublevel
point that stays below a prescribed later time. -/
theorem exists_rational_below_before {f : C(I, ℝ)} {m t : I} {p : ℝ}
    (htp : (t : ℝ) < p) (hp1 : p ≤ 1) (hbelow : f t < f m) :
    ∃ u : {u : ℚ // 0 ≤ u ∧ u ≤ 1}, (t : ℝ) < u.1 ∧ (u.1 : ℝ) < p ∧
      f (excursionRationalUnitPoint u.1 u.2.1 u.2.2) < f m := by
  have hopen : IsOpen {s : I | f s < f m} := isOpen_lt f.continuous continuous_const
  have hnhds : {s : I | f s < f m} ∈ 𝓝 t := hopen.mem_nhds hbelow
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let z : ℝ := min p ((t : ℝ) + ε / 2)
  have htz : (t : ℝ) < z := by
    dsimp [z]
    exact lt_min htp (by linarith)
  obtain ⟨u, htu, huz⟩ := exists_rat_btwn htz
  have hup : (u : ℝ) < p := lt_of_lt_of_le huz (min_le_left _ _)
  have hu0 : 0 ≤ u := by
    exact_mod_cast (le_trans t.property.1 (le_of_lt htu))
  have hu1 : u ≤ 1 := by exact_mod_cast le_trans hup.le hp1
  let uI : I := excursionRationalUnitPoint u hu0 hu1
  have hdist : dist (u : ℝ) (t : ℝ) < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
    have hupper : (u : ℝ) < (t : ℝ) + ε / 2 :=
      lt_of_lt_of_le huz (min_le_right _ _)
    linarith
  have huBelow : f uI < f m := hball (Metric.mem_ball.mpr (by
    simpa [uI, excursionRationalUnitPoint, Subtype.dist_eq] using hdist))
  exact ⟨⟨u, hu0, hu1⟩, htu, hup, huBelow⟩

/-- A strict sublevel point can be approximated from its left by a rational strict sublevel point
that lies after a prescribed earlier time. -/
theorem exists_rational_below_after {f : C(I, ℝ)} {m t : I} {q : ℝ}
    (hqt : q < (t : ℝ)) (hq0 : 0 ≤ q) (hbelow : f t < f m) :
    ∃ v : {v : ℚ // 0 ≤ v ∧ v ≤ 1}, q < v.1 ∧ f
      (excursionRationalUnitPoint v.1 v.2.1 v.2.2) < f m := by
  have hopen : IsOpen {s : I | f s < f m} := isOpen_lt f.continuous continuous_const
  have hnhds : {s : I | f s < f m} ∈ 𝓝 t := hopen.mem_nhds hbelow
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let z : ℝ := max q ((t : ℝ) - ε / 2)
  have hzt : z < (t : ℝ) := by
    dsimp [z]
    exact max_lt hqt (by linarith)
  obtain ⟨v, hzv, hvt⟩ := exists_rat_btwn hzt
  have hvq : q < (v : ℝ) := lt_of_le_of_lt (le_max_left _ _) (by exact_mod_cast hzv)
  have hv0 : 0 ≤ v := by exact_mod_cast le_trans hq0 hvq.le
  have hv1 : v ≤ 1 := by exact_mod_cast le_trans hvt.le t.property.2
  let vI : I := excursionRationalUnitPoint v hv0 hv1
  have hdist : dist (v : ℝ) (t : ℝ) < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hvt)]
    have hlow : (t : ℝ) - ε / 2 < (v : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (by exact_mod_cast hzv)
    linarith
  have hvBelow : f vI < f m := hball (Metric.mem_ball.mpr (by
    simpa [vI, excursionRationalUnitPoint, Subtype.dist_eq] using hdist))
  exact ⟨⟨v, hv0, hv1⟩, hvq, hvBelow⟩

/-- The two-sided rational interval event excludes an equal split at one interior local minimum
whose below-level sets are nonempty on both sides. -/
theorem noEqualSplit_at_localMin_of_twoSidedRationalIntervalArgminCondition
    (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hrat : HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f)
    {m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => f t) m)
    (hbelow : ({t : I | t ≤ m ∧ f t < f m}).Nonempty ∧
      ({t : I | m ≤ t ∧ f t < f m}).Nonempty) :
    (m : ℝ) - (excursionLeftBoundary f m : ℝ) ≠
      (excursionRightBoundary f m : ℝ) - (m : ℝ) := by
  obtain ⟨hleft, hright⟩ := hbelow
  obtain ⟨p, q, hp, hpm, hmq, hq, huniq⟩ :=
    exists_rational_interval_isolating_localMin f hprops hm₀ hm₁ hmin
  have hp0 : (0 : ℝ) ≤ p := le_of_lt (by exact_mod_cast hp)
  have hp1 : (p : ℝ) ≤ 1 := le_of_lt (lt_trans hpm hmq |>.trans hq)
  have hq0 : (0 : ℝ) ≤ q := le_trans (le_of_lt hm₀) hmq.le
  have hq1 : (q : ℝ) ≤ 1 := le_of_lt hq
  let a : I := excursionRationalUnitPoint p (by exact_mod_cast hp0)
    (by exact_mod_cast hp1)
  let b : I := excursionRationalUnitPoint q (by exact_mod_cast hq0)
    (by exact_mod_cast hq1)
  have hab : (a : ℝ) < (b : ℝ) := by
    simpa [a, b, excursionRationalUnitPoint] using (lt_trans hpm hmq)
  have harguniq : ∀ t : I, (a : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (b : ℝ) →
      t ≠ m → f m < f t := by
    intro t hat htb hne
    apply huniq t _ _ hne
    · simpa [a, excursionRationalUnitPoint] using hat
    · simpa [b, excursionRationalUnitPoint] using htb
  have harg : affineIntervalFirstArgmin f a b = m :=
    affineIntervalFirstArgmin_eq_of_unique_minimum f a b m hab
      (by exact_mod_cast hpm.le) (by exact_mod_cast hmq.le) harguniq
  have hleftbound : (excursionLeftBoundary f m : ℝ) ≤ p := by
    have hp0' : 0 ≤ (p : ℝ) := hp0
    exact excursionLeftBoundary_le_of_uniqueMinOnInterval f m hp0' hp1 hmq.le
      (fun t hpt htq hne => huniq t (by exact_mod_cast hpt) (by exact_mod_cast htq) hne)
  have hrightbound : (q : ℝ) ≤ (excursionRightBoundary f m : ℝ) :=
    le_excursionRightBoundary_of_uniqueMinOnInterval f m hq0 hq1 hpm.le
      (fun t hpt htq hne => huniq t (by exact_mod_cast hpt) (by exact_mod_cast htq) hne)
  rcases hleft with ⟨t, htm, htb⟩
  have htleft : (t : ℝ) ≤ (excursionLeftBoundary f m : ℝ) := by
    have htmem : t ∈ {s : I | s ≤ m ∧ f s < f m} := ⟨htm, htb⟩
    have htbdd : BddAbove {s : I | s ≤ m ∧ f s < f m} :=
      ⟨m, fun s hs => hs.1⟩
    have htI : t ≤ excursionLeftBoundary f m := by
      dsimp [excursionLeftBoundary]
      exact le_csSup htbdd htmem
    exact_mod_cast htI
  have htp : (t : ℝ) < p := by
    by_contra hnot
    have hpt : p ≤ (t : ℝ) := le_of_not_gt hnot
    have htq : (t : ℝ) ≤ q :=
      le_trans (le_trans htleft hleftbound) (le_of_lt (lt_trans hpm hmq))
    have hne : t ≠ m := by
      intro heq
      subst t
      exact (lt_irrefl (f m)) htb
    exact (not_lt_of_ge (le_of_lt (huniq t hpt htq hne))) htb
  obtain ⟨u, htu, hup, huBelow⟩ := exists_rational_below_before htp hp1 htb
  rcases hright with ⟨s, hms, hsb⟩
  have hqs : (q : ℝ) < (s : ℝ) := by
    by_contra hnot
    have hsq : (s : ℝ) ≤ q := le_of_not_gt hnot
    have hps : (p : ℝ) ≤ (s : ℝ) := le_trans hpm.le (by exact_mod_cast hms)
    have hne : s ≠ m := by
      intro heq
      subst s
      exact (lt_irrefl (f m)) hsb
    exact (not_lt_of_ge (le_of_lt (huniq s hps hsq hne))) hsb
  obtain ⟨v, hqv, hvBelow⟩ := exists_rational_below_after hqs hq0 hsb
  have hvalid : 0 ≤ u.1 ∧ u.1 < p ∧ 0 < p ∧ p < q ∧ q < v.1 ∧ v.1 ≤ 1 := by
    refine ⟨u.2.1, ?_, ?_, ?_, ?_, v.2.2⟩
    · exact_mod_cast hup
    · exact_mod_cast hp
    · exact_mod_cast lt_trans hpm hmq
    · exact_mod_cast hqv
  let x : I := excursionRationalUnitPoint u.1 u.2.1 u.2.2
  let y : I := excursionRationalUnitPoint v.1 v.2.1 v.2.2
  have hvalid' := hrat u.1 p q v.1
  unfold rationalIntervalArgminSplitUnequalWithBelowSides at hvalid'
  rw [dite_eq_left hvalid] at hvalid'
  let hcond : a < affineIntervalFirstArgmin f a b ∧
      affineIntervalFirstArgmin f a b < b ∧
      f x < f (affineIntervalFirstArgmin f a b) ∧
      f y < f (affineIntervalFirstArgmin f a b) := by
    rw [harg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast hpm
    · exact_mod_cast hmq
    · simpa [x, excursionRationalUnitPoint] using huBelow
    · simpa [y, excursionRationalUnitPoint] using hvBelow
  rw [dite_eq_left hcond] at hvalid'
  have hUnequal : (rationalIntervalSplitDurations f a b).1 ≠
      (rationalIntervalSplitDurations f a b).2 := hvalid'
  have hUnequalM : (m : ℝ) - rationalExcursionLeftBoundary f m ≠
      rationalExcursionRightBoundary f m - (m : ℝ) := by
    simpa [rationalIntervalSplitDurations, harg] using hUnequal
  intro heq
  apply hUnequalM
  rw [rationalExcursionLeftBoundary_eq f m,
    rationalExcursionRightBoundary_eq f m]
  exact heq

/-- The two-sided rational interval event excludes equal splits at every interior local minimum
whose below-level sets are nonempty on both sides. -/
theorem hasNoEqualSplit_of_twoSidedRationalIntervalArgminCondition
    (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hbelow : ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I => f t) m →
      ({t : I | t ≤ m ∧ f t < f m}).Nonempty ∧
        ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (hrat : HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f) :
    HasNoEqualSplit f := by
  intro m hm₀ hm₁ hmin
  exact noEqualSplit_at_localMin_of_twoSidedRationalIntervalArgminCondition
    f hprops hrat hm₀ hm₁ hmin (hbelow m hm₀ hm₁ hmin)

/-- A rational interval event on a cyclically shifted path excludes an equal split at a source
minimum when the cut lies strictly before its left sublevel boundary. -/
theorem noEqualSplit_at_localMin_of_rationalCondition_after_cyclicCut
    (f F : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima F)
    (hrat : HasNoEqualSplitAtRationalIntervalArgminWithBelowSides F)
    {τ m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hend : f 0 = f 1)
    (hF : ∀ t : I, F t = cyclicShiftUnitInterval f τ t)
    (hmin : IsLocalMin (fun t : I => f t) m)
    (hbelow : ({t : I | t ≤ m ∧ f t < f m}).Nonempty ∧
      ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (hτg : (τ : ℝ) < (excursionLeftBoundary f m : ℝ)) :
    (m : ℝ) - (excursionLeftBoundary f m : ℝ) ≠
      (excursionRightBoundary f m : ℝ) - (m : ℝ) := by
  have hgM := excursionLeftBoundary_le f m
  have hτm : τ ≤ m := by
    apply Subtype.coe_le_coe.mpr
    exact le_trans (by exact_mod_cast le_of_lt hτg) (by exact_mod_cast hgM)
  let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτm),
    by have := m.property.2; have := τ.property.1; linarith⟩
  have hm'₀ : 0 < (m' : ℝ) := by
    dsimp [m']
    have hgM' : (excursionLeftBoundary f m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgM
    linarith
  have hm'₁ : (m' : ℝ) < 1 := by
    dsimp [m']
    have hτ0 : 0 ≤ (τ : ℝ) := τ.property.1
    linarith
  have hmin' := isLocalMin_cyclicShiftUnitInterval hm₀ hm₁ hτm hF hmin
  have hbelow' := belowSets_cyclicShift_beforeLeftBoundary hm₁ hτg hend hF hbelow
  have hneq' := noEqualSplit_at_localMin_of_twoSidedRationalIntervalArgminCondition
    F hprops hrat hm'₀ hm'₁ hmin' hbelow'
  have hsplit := excursionSplitDurations_cyclicShift_iff
    (by exact_mod_cast le_of_lt hτg) hm₁ hend hF hbelow.2
  dsimp [m'] at hsplit hneq'
  intro heq
  exact hneq' (hsplit.mpr heq)

/-- Rational offsets arbitrarily close to the global cut suffice: choose one before the left
sublevel boundary, rotate there, and apply the pointwise rational interval criterion. -/
theorem noEqualSplit_at_localMin_of_rationalOffsetCuts
    (E : C(I, ℝ))
    {m τ : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hτ₁ : (τ : ℝ) < 1)
    (hend : E 0 = E 1)
    (hmin : IsLocalMin (fun t : I => E t) m)
    (hbelow : ({t : I | t ≤ m ∧ E t < E m}).Nonempty ∧
      ({t : I | m ≤ t ∧ E t < E m}).Nonempty)
    (hgpos : 0 < (excursionLeftBoundary E m : ℝ))
    (hcuts : ∀ (r : ℚ) (hτr : (τ : ℝ) < (r : ℝ)) (hr1 : (r : ℝ) < 1),
      ∃ F : C(I, ℝ),
        (∀ t : I, F t = cyclicShiftUnitInterval E
          ⟨(r : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτr.le),
            by have := τ.property.1; linarith⟩ t) ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima F ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides F) :
    (m : ℝ) - (excursionLeftBoundary E m : ℝ) ≠
      (excursionRightBoundary E m : ℝ) - (m : ℝ) := by
  let g : ℝ := (excursionLeftBoundary E m : ℝ)
  let u : ℝ := min 1 ((τ : ℝ) + g)
  have hτu : (τ : ℝ) < u := by
    dsimp [u, g]
    exact lt_min hτ₁ (by linarith)
  obtain ⟨r, hτr, hru⟩ := exists_rat_btwn hτu
  have hrg : (r : ℝ) < (τ : ℝ) + g := lt_of_lt_of_le hru (min_le_right _ _)
  have hr1 : (r : ℝ) < 1 := lt_of_lt_of_le hru (min_le_left _ _)
  have hcut : (τ : ℝ) < (r : ℝ) := hτr
  obtain ⟨F, hF, hpropsF, hratF⟩ := hcuts r hcut hr1
  let δ : I := ⟨(r : ℝ) - (τ : ℝ), sub_nonneg.mpr hcut.le,
    by have := τ.property.1; linarith⟩
  have hδg : (δ : ℝ) < (excursionLeftBoundary E m : ℝ) := by
    dsimp [δ, g] at *
    linarith
  exact noEqualSplit_at_localMin_of_rationalCondition_after_cyclicCut
    E F hpropsF hratF hm₀ hm₁ hend hF hmin hbelow hδg

/-- Absolute rational bridge cuts give the rational offset cuts of any fixed cyclic shift of the
bridge. -/
theorem rationalOffsetCuts_of_absoluteRationalCuts
    (f E : C(I, ℝ)) (τ : I)
    (hend : f 0 = f 1)
    (hE : ∀ t : I, E t = cyclicShiftUnitInterval f τ t)
    (hcuts : ∀ r : {r : ℚ // 0 < r ∧ r < 1},
      ∃ G : C(I, ℝ),
        (∀ t : I, G t = f (cyclicPoint
          (excursionRationalUnitPoint r.1
            (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
            f (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima G ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides G) :
    ∀ (r : ℚ) (hτr : (τ : ℝ) < (r : ℝ)) (hr1 : (r : ℝ) < 1),
      ∃ G : C(I, ℝ),
        (∀ t : I, G t = cyclicShiftUnitInterval E
          ⟨(r : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτr.le),
            by have := τ.property.1; linarith⟩ t) ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima G ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides G := by
  intro r hτr hr1
  have hr0 : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt τ.property.1 hτr
  have hr0Q : 0 < r := by exact_mod_cast hr0
  have hr1Q : r < 1 := by exact_mod_cast hr1
  let rI : I := excursionRationalUnitPoint r
    (by exact_mod_cast hr0Q.le) (by exact_mod_cast hr1Q.le)
  let δ : I := ⟨(r : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτr.le),
    by have := τ.property.1; linarith⟩
  obtain ⟨G, hG, hpropsG, hratG⟩ := hcuts ⟨r, hr0Q, hr1Q⟩
  have hsum : (τ : ℝ) + (δ : ℝ) = (r : ℝ) := by
    dsimp [δ]
    ring
  have hrot : rotateUnitInterval τ δ = rI := by
    apply Subtype.ext
    rw [rotateUnitInterval_eq_of_add_lt (add_nonneg τ.property.1 δ.property.1)
      (by rw [hsum]; exact hr1)]
    exact hsum
  have hGshift : ∀ t : I, G t = cyclicShiftUnitInterval f rI t := by
    intro t
    rw [hG t, LISPowerLaw.Proofs.BridgeLaw.cyclicPoint_eval_eq_rotate hend rI t]
    unfold cyclicShiftUnitInterval
    have hrIeq : excursionRationalUnitPoint r
        (by exact_mod_cast hr0Q.le) (by exact_mod_cast hr1Q.le) = rI := rfl
    rw [hrIeq]
  refine ⟨G, ?_, hpropsG, hratG⟩
  intro t
  have hcomp := cyclicShiftUnitInterval_compose f E τ δ t hE
  rw [hrot] at hcomp
  calc
    G t = cyclicShiftUnitInterval f rI t := hGshift t
    _ = cyclicShiftUnitInterval E δ t := (hcomp).symm

/-- A cyclic shift of a bridge has no equal split at any positive interior local minimum if every
absolute rational bridge cut satisfies the rational interval criterion. -/
theorem noEqualSplit_at_localMin_of_absoluteRationalCuts
    (f E : C(I, ℝ)) (τ : I)
    (hend : f 0 = f 1)
    (hE : ∀ t : I, E t = cyclicShiftUnitInterval f τ t)
    (hcuts : ∀ r : {r : ℚ // 0 < r ∧ r < 1},
      ∃ G : C(I, ℝ),
        (∀ t : I, G t = f (cyclicPoint
          (excursionRationalUnitPoint r.1
            (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
            f (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima G ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides G)
    {m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hτ₁ : (τ : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => E t) m)
    (hbelow : ({t : I | t ≤ m ∧ E t < E m}).Nonempty ∧
      ({t : I | m ≤ t ∧ E t < E m}).Nonempty)
    (hgpos : 0 < (excursionLeftBoundary E m : ℝ)) :
    (m : ℝ) - (excursionLeftBoundary E m : ℝ) ≠
      (excursionRightBoundary E m : ℝ) - (m : ℝ) := by
  have hoff := rationalOffsetCuts_of_absoluteRationalCuts f E τ hend hE hcuts
  have hrot : rotateUnitInterval τ 0 = rotateUnitInterval τ 1 := by
    apply Subtype.ext
    dsimp [rotateUnitInterval]
    simp [Int.fract_add_one]
  have hEend : E 0 = E 1 := by
    rw [hE 0, hE 1]
    unfold cyclicShiftUnitInterval
    rw [hrot]
  exact noEqualSplit_at_localMin_of_rationalOffsetCuts E hm₀ hm₁ hτ₁ hEend
    hmin hbelow hgpos hoff

/-- Every interior local minimum of a cyclic shift has unequal adjacent excursion durations if the
bridge satisfies the absolute rational-cut event and the shifted path has below witnesses on both
sides with a positive left boundary. -/
theorem hasNoEqualSplit_of_absoluteRationalCuts
    (f E : C(I, ℝ)) (τ : I)
    (hend : f 0 = f 1)
    (hE : ∀ t : I, E t = cyclicShiftUnitInterval f τ t)
    (hcuts : ∀ r : {r : ℚ // 0 < r ∧ r < 1},
      ∃ G : C(I, ℝ),
        (∀ t : I, G t = f (cyclicPoint
          (excursionRationalUnitPoint r.1
            (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le)) t) -
            f (excursionRationalUnitPoint r.1
              (by exact_mod_cast r.2.1.le) (by exact_mod_cast r.2.2.le))) ∧
        LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima G ∧
        HasNoEqualSplitAtRationalIntervalArgminWithBelowSides G)
    (hτ₁ : (τ : ℝ) < 1)
    (hbelow : ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I => E t) m →
      ({t : I | t ≤ m ∧ E t < E m}).Nonempty ∧
        ({t : I | m ≤ t ∧ E t < E m}).Nonempty)
    (hgpos : ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I => E t) m →
      0 < (excursionLeftBoundary E m : ℝ)) :
    HasNoEqualSplit E := by
  intro m hm₀ hm₁ hmin
  exact noEqualSplit_at_localMin_of_absoluteRationalCuts f E τ hend hE hcuts
    hm₀ hm₁ hτ₁ hmin (hbelow m hm₀ hm₁ hmin) (hgpos m hm₀ hm₁ hmin)

/-- A path with no equal split at any interior local minimum satisfies the two-sided rational
interval event. -/
theorem rationalIntervalArgminWithBelowSides_of_hasNoEqualSplit
    (f : C(I, ℝ)) (hno : HasNoEqualSplit f) :
    HasNoEqualSplitAtRationalIntervalArgminWithBelowSides f := by
  intro u p q v
  by_cases hv : 0 ≤ u ∧ u < p ∧ 0 < p ∧ p < q ∧ q < v ∧ v ≤ 1
  · let x : I := excursionRationalUnitPoint u (by exact_mod_cast hv.1)
      (by
        exact le_trans hv.2.1.le
          (le_trans hv.2.2.2.1.le (le_trans hv.2.2.2.2.1.le hv.2.2.2.2.2)))
    let a : I := excursionRationalUnitPoint p (by exact_mod_cast hv.2.2.1.le)
      (by exact le_trans hv.2.2.2.1.le (le_trans hv.2.2.2.2.1.le hv.2.2.2.2.2))
    let b : I := excursionRationalUnitPoint q
      (by exact le_trans hv.2.2.1.le hv.2.2.2.1.le)
      (by exact le_trans hv.2.2.2.2.1.le hv.2.2.2.2.2)
    let y : I := excursionRationalUnitPoint v
      (by exact le_trans hv.2.2.1.le (le_trans hv.2.2.2.1.le hv.2.2.2.2.1.le))
      (by exact_mod_cast hv.2.2.2.2.2)
    let m : I := affineIntervalFirstArgmin f a b
    by_cases hm : a < m ∧ m < b ∧ f x < f m ∧ f y < f m
    · have hab : a < b := by
        apply Subtype.coe_lt_coe.mpr
        simpa [a, b, excursionRationalUnitPoint] using
          (show (p : ℝ) < q by exact_mod_cast hv.2.2.2.1)
      have ha0 : 0 < (a : ℝ) := by
        simpa [a, excursionRationalUnitPoint] using
          (show (0 : ℝ) < p by exact_mod_cast hv.2.2.1)
      have hm₀ : 0 < (m : ℝ) := lt_trans ha0 (by exact_mod_cast hm.1)
      have hm₁ : (m : ℝ) < 1 := by
        have hmb : (m : ℝ) < (b : ℝ) := by exact_mod_cast hm.2.1
        have hb1 : (b : ℝ) ≤ 1 := by
          change (q : ℝ) ≤ 1
          exact_mod_cast (le_trans hv.2.2.2.2.1.le hv.2.2.2.2.2)
        exact hmb.trans_le hb1
      let param := affineIntervalParam a b
      let arg := LISPowerLaw.firstArgmin (f.comp param)
      have hminOn : IsMinOn (fun t : I => f t) (Set.Icc a b) m := by
        intro t ht
        obtain ⟨z, hz⟩ := exists_affineIntervalParam_eq a b t
          (by exact_mod_cast (show (a : ℝ) < b from by exact_mod_cast hab))
          (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
        have hargmin := firstArgmin_is_minimum (f.comp param) z
        change f m ≤ f t
        rw [show m = affineIntervalFirstArgmin f a b by rfl]
        simpa [affineIntervalFirstArgmin, param, arg, hz] using hargmin
      have hmin : IsLocalMin (fun t : I => f t) m :=
        hminOn.isLocalMin (Icc_mem_nhds hm.1 hm.2.1)
      have hneq := hno m hm₀ hm₁ hmin
      have hneqR : (m : ℝ) - rationalExcursionLeftBoundary f m ≠
          rationalExcursionRightBoundary f m - (m : ℝ) := by
        rw [rationalExcursionLeftBoundary_eq f m,
          rationalExcursionRightBoundary_eq f m]
        exact hneq
      have hneqSplit : (rationalIntervalSplitDurations f a b).1 ≠
          (rationalIntervalSplitDurations f a b).2 := by
        simpa [rationalIntervalSplitDurations, m] using hneqR
      simpa [rationalIntervalArgminSplitUnequalWithBelowSides, hv, hm, x, a, b, y, m] using hneqSplit
    · unfold rationalIntervalArgminSplitUnequalWithBelowSides
      simp [hv, hm, x, a, b, y, m]
  · unfold rationalIntervalArgminSplitUnequalWithBelowSides
    simp [hv]

/-- Strict positivity in the interior together with zero endpoints gives two-sided strict
sublevel witnesses at every interior time, and makes the left sublevel boundary positive. -/
theorem belowSets_and_positiveLeftBoundary_of_positiveInterior
    (f : C(I, ℝ)) (hzero0 : f 0 = 0) (hzero1 : f 1 = 0)
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t)
    {m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1) :
    ({t : I | t ≤ m ∧ f t < f m}).Nonempty ∧
      ({t : I | m ≤ t ∧ f t < f m}).Nonempty ∧
      0 < (excursionLeftBoundary f m : ℝ) := by
  have hmpos := hpos m hm₀ hm₁
  have hleft : ({t : I | t ≤ m ∧ f t < f m}).Nonempty :=
    ⟨0, by exact_mod_cast hm₀.le, by rw [hzero0]; exact hmpos⟩
  have hright : ({t : I | m ≤ t ∧ f t < f m}).Nonempty :=
    ⟨1, (le_of_lt hm₁), by rw [hzero1]; exact hmpos⟩
  obtain ⟨p, h0p, hpM⟩ := exists_rat_btwn (show (0 : ℝ) < (m : ℝ) from hm₀)
  have hp1 : (p : ℝ) ≤ 1 := le_trans hpM.le (le_of_lt hm₁)
  obtain ⟨u, h0u, hup, huBelow⟩ := exists_rational_below_before
    (f := f) (m := m) (t := 0) h0p hp1 (by
    rw [hzero0]
    exact hmpos)
  let uI : I := excursionRationalUnitPoint u.1 u.2.1 u.2.2
  have huMem : uI ∈ {t : I | t ≤ m ∧ f t < f m} := by
    refine ⟨?_, ?_⟩
    · apply Subtype.coe_le_coe.mpr
      change (u.1 : ℝ) ≤ (m : ℝ)
      exact le_trans hup.le hpM.le
    · simpa [uI, excursionRationalUnitPoint] using huBelow
  have hleftBdd : BddAbove {t : I | t ≤ m ∧ f t < f m} :=
    ⟨m, fun t ht => ht.1⟩
  have huBound : uI ≤ excursionLeftBoundary f m := by
    dsimp [excursionLeftBoundary]
    exact le_csSup hleftBdd huMem
  have huPositive : 0 < (uI : ℝ) := by exact_mod_cast h0u
  exact ⟨hleft, hright, lt_of_lt_of_le huPositive (by exact_mod_cast huBound)⟩

/-- An interior first argmin on a nondegenerate interval is a local minimum of the path. -/
theorem affineIntervalFirstArgmin_isLocalMin {f : C(I, ℝ)} {a b : I}
    (hab : a < b) {m : I} (hm : m = affineIntervalFirstArgmin f a b)
    (ham : a < m) (hmb : m < b) : IsLocalMin (fun t : I => f t) m := by
  let u := affineIntervalParam a b
  let s := LISPowerLaw.firstArgmin (f.comp u)
  have hminOn : IsMinOn (fun t : I => f t) (Set.Icc a b) m := by
    intro t ht
    obtain ⟨z, hz⟩ := exists_affineIntervalParam_eq a b t
      (by exact_mod_cast (show (a : ℝ) < b from by exact_mod_cast hab))
      (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
    have hmin := firstArgmin_is_minimum (f.comp u) z
    change f m ≤ f t
    rw [hm]
    simpa [affineIntervalFirstArgmin, u, s, hz] using hmin
  exact hminOn.isLocalMin (Icc_mem_nhds ham hmb)
end LISPowerLaw.Proofs.ExcursionRegularity

end
