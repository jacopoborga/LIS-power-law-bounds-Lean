module

public import LISPowerLaw.Proofs.Subordinator.SubordinatorSkeleton

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The first rational time at which a rational skeleton exceeds a level. -/
noncomputable def rationalPassageTime (f : ℚ≥0 → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0, if a < f q then (q : ℝ≥0∞) else ∞

/-- Rational passage time is a measurable statistic of the rational skeleton. -/
theorem measurable_rationalPassageTime (a : ℝ) :
    Measurable (fun f : ℚ≥0 → ℝ => rationalPassageTime f a) := by
  unfold rationalPassageTime
  apply Measurable.iInf
  intro q
  exact Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply q)) measurable_const measurable_const

/-- Passage time is jointly measurable in the rational skeleton and the level. -/
theorem measurable_rationalPassageTime_joint :
    Measurable (fun p : (ℚ≥0 → ℝ) × ℝ => rationalPassageTime p.1 p.2) := by
  unfold rationalPassageTime
  apply Measurable.iInf
  intro q
  exact Measurable.ite
    (measurableSet_lt measurable_snd ((measurable_pi_apply q).comp measurable_fst))
    measurable_const measurable_const

/-- The finite time coordinate extracted from rational passage time is measurable. -/
theorem measurable_rationalPassageNNTime (a : ℝ) :
    Measurable (fun f : ℚ≥0 → ℝ => (rationalPassageTime f a).toNNReal) :=
  ENNReal.measurable_toNNReal.comp (measurable_rationalPassageTime a)

/-- A rational passage time is below a cutoff exactly when the level is crossed
at some rational time below that cutoff. -/
theorem rationalPassageTime_lt_iff (f : ℚ≥0 → ℝ) (a : ℝ) (t : ℝ≥0) :
    rationalPassageTime f a < t ↔ ∃ q : ℚ≥0, a < f q ∧ q < t := by
  rw [rationalPassageTime, iInf_lt_iff]
  constructor
  · rintro ⟨q, hq⟩
    by_cases hcross : a < f q
    · refine ⟨q, hcross, ?_⟩
      have hq' : (q : ℝ≥0∞) < (t : ℝ≥0∞) := by simpa [hcross] using hq
      exact_mod_cast hq'
    · simp [hcross] at hq
  · rintro ⟨q, hcross, hqt⟩
    refine ⟨q, ?_⟩
    have hqt' : (q : ℝ≥0∞) < (t : ℝ≥0∞) := by exact_mod_cast hqt
    simpa [hcross] using hqt'

/-- The value immediately before the rational passage time, reconstructed from the skeleton. -/
noncomputable def rationalPassageLeftValue (f : ℚ≥0 → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨆ q : ℚ≥0, if (q : ℝ≥0∞) < rationalPassageTime f a then
    ENNReal.ofReal (max 0 (f q)) else 0

/-- The value immediately after the rational passage time, reconstructed from the skeleton. -/
noncomputable def rationalPassageRightValue (f : ℚ≥0 → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0, if rationalPassageTime f a < (q : ℝ≥0∞) then
    ENNReal.ofReal (max 0 (f q)) else ∞

/-- The jump point encoded by a vertical level in the rational skeleton.  Invalid levels are
sent to a harmless positive-size default so the map is defined everywhere. -/
noncomputable def rationalLevelJumpData (f : ℚ≥0 → ℝ) (a : ℝ) :
    ℝ≥0 × Set.Ioi (0 : ℝ) :=
  ((rationalPassageTime f a).toNNReal,
    ⟨if 0 < (rationalPassageRightValue f a).toReal -
        (rationalPassageLeftValue f a).toReal then
      (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal
    else 1, by
      change 0 < if 0 < (rationalPassageRightValue f a).toReal -
          (rationalPassageLeftValue f a).toReal then
        (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal
      else 1
      split_ifs <;> positivity⟩)

/-- The left endpoint at a rational passage time is measurable in the skeleton. -/
theorem measurable_rationalPassageLeftValue (a : ℝ) :
    Measurable (fun f : ℚ≥0 → ℝ => rationalPassageLeftValue f a) := by
  unfold rationalPassageLeftValue
  apply Measurable.iSup
  intro q
  have hτ := measurable_rationalPassageTime a
  have hcond : MeasurableSet {f : ℚ≥0 → ℝ | (q : ℝ≥0∞) < rationalPassageTime f a} :=
    measurableSet_lt measurable_const hτ
  have hval : Measurable (fun f : ℚ≥0 → ℝ => ENNReal.ofReal (max 0 (f q))) := by
    exact ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_pi_apply q))
  exact Measurable.ite hcond hval measurable_const

/-- The reconstructed left endpoint is jointly measurable in skeleton and level. -/
theorem measurable_rationalPassageLeftValue_joint :
    Measurable (fun p : (ℚ≥0 → ℝ) × ℝ => rationalPassageLeftValue p.1 p.2) := by
  unfold rationalPassageLeftValue
  apply Measurable.iSup
  intro q
  have hτ := measurable_rationalPassageTime_joint
  have hcond : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ |
      (q : ℝ≥0∞) < rationalPassageTime p.1 p.2} :=
    measurableSet_lt measurable_const hτ
  have hval : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      ENNReal.ofReal (max 0 (p.1 q))) := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.max ((measurable_pi_apply q).comp measurable_fst))
  exact Measurable.ite hcond hval measurable_const

/-- The right endpoint at a rational passage time is measurable in the skeleton. -/
theorem measurable_rationalPassageRightValue (a : ℝ) :
    Measurable (fun f : ℚ≥0 → ℝ => rationalPassageRightValue f a) := by
  unfold rationalPassageRightValue
  apply Measurable.iInf
  intro q
  have hτ := measurable_rationalPassageTime a
  have hcond : MeasurableSet {f : ℚ≥0 → ℝ | rationalPassageTime f a < (q : ℝ≥0∞)} :=
    measurableSet_lt hτ measurable_const
  have hval : Measurable (fun f : ℚ≥0 → ℝ => ENNReal.ofReal (max 0 (f q))) := by
    exact ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_pi_apply q))
  exact Measurable.ite hcond hval measurable_const

/-- The reconstructed right endpoint is jointly measurable in skeleton and level. -/
theorem measurable_rationalPassageRightValue_joint :
    Measurable (fun p : (ℚ≥0 → ℝ) × ℝ => rationalPassageRightValue p.1 p.2) := by
  unfold rationalPassageRightValue
  apply Measurable.iInf
  intro q
  have hτ := measurable_rationalPassageTime_joint
  have hcond : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ |
      rationalPassageTime p.1 p.2 < (q : ℝ≥0∞)} :=
    measurableSet_lt hτ measurable_const
  have hval : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      ENNReal.ofReal (max 0 (p.1 q))) := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.max ((measurable_pi_apply q).comp measurable_fst))
  exact Measurable.ite hcond hval measurable_const

/-- The candidate jump size read from the two rationally reconstructed endpoints is measurable. -/
theorem measurable_rationalPassageJumpSize (a : ℝ) :
    Measurable (fun f : ℚ≥0 → ℝ =>
      (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal) := by
  exact (ENNReal.measurable_toReal.comp (measurable_rationalPassageRightValue a)).sub
    (ENNReal.measurable_toReal.comp (measurable_rationalPassageLeftValue a))

/-- The reconstructed jump size is jointly measurable in skeleton and level. -/
theorem measurable_rationalPassageJumpSize_joint :
    Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      (rationalPassageRightValue p.1 p.2).toReal -
        (rationalPassageLeftValue p.1 p.2).toReal) := by
  exact (ENNReal.measurable_toReal.comp measurable_rationalPassageRightValue_joint).sub
    (ENNReal.measurable_toReal.comp measurable_rationalPassageLeftValue_joint)

/-- The level-to-jump-point statistic is measurable in the rational skeleton. -/
theorem measurable_rationalLevelJumpData (a : ℝ) :
    Measurable (fun f : ℚ≥0 → ℝ => rationalLevelJumpData f a) := by
  have hsize := measurable_rationalPassageJumpSize a
  have hpositive : MeasurableSet {f : ℚ≥0 → ℝ | 0 <
      (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal} :=
    measurableSet_lt measurable_const hsize
  have hcoe : Measurable (fun f : ℚ≥0 → ℝ =>
      if 0 < (rationalPassageRightValue f a).toReal -
          (rationalPassageLeftValue f a).toReal then
        (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal
      else 1) := Measurable.ite hpositive hsize measurable_const
  have hsubtype : Measurable (fun f : ℚ≥0 → ℝ =>
      (⟨if 0 < (rationalPassageRightValue f a).toReal -
          (rationalPassageLeftValue f a).toReal then
        (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal
      else 1, by
        change 0 < if 0 < (rationalPassageRightValue f a).toReal -
            (rationalPassageLeftValue f a).toReal then
          (rationalPassageRightValue f a).toReal - (rationalPassageLeftValue f a).toReal
        else 1
        split_ifs <;> positivity⟩ : Set.Ioi (0 : ℝ))) :=
    Measurable.subtype_mk hcoe
  exact Measurable.prod (measurable_rationalPassageNNTime a) hsubtype

/-- The level-to-jump-point map is jointly measurable in skeleton and level. -/
theorem measurable_rationalLevelJumpData_joint :
    Measurable (fun p : (ℚ≥0 → ℝ) × ℝ => rationalLevelJumpData p.1 p.2) := by
  have hsize := measurable_rationalPassageJumpSize_joint
  have hpositive : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ |
      0 < (rationalPassageRightValue p.1 p.2).toReal -
        (rationalPassageLeftValue p.1 p.2).toReal} :=
    measurableSet_lt measurable_const hsize
  have hcoe : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      if 0 < (rationalPassageRightValue p.1 p.2).toReal -
          (rationalPassageLeftValue p.1 p.2).toReal then
        (rationalPassageRightValue p.1 p.2).toReal -
          (rationalPassageLeftValue p.1 p.2).toReal
      else 1) := Measurable.ite hpositive hsize measurable_const
  have hsubtype : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      (⟨if 0 < (rationalPassageRightValue p.1 p.2).toReal -
          (rationalPassageLeftValue p.1 p.2).toReal then
        (rationalPassageRightValue p.1 p.2).toReal -
          (rationalPassageLeftValue p.1 p.2).toReal
      else 1, by
        change 0 < if 0 < (rationalPassageRightValue p.1 p.2).toReal -
            (rationalPassageLeftValue p.1 p.2).toReal then
          (rationalPassageRightValue p.1 p.2).toReal -
            (rationalPassageLeftValue p.1 p.2).toReal
        else 1
        split_ifs <;> positivity⟩ : Set.Ioi (0 : ℝ))) :=
    Measurable.subtype_mk hcoe
  exact Measurable.prod
    (ENNReal.measurable_toNNReal.comp measurable_rationalPassageTime_joint) hsubtype

/-- Integrating a measurable weight over positive levels of the skeleton is measurable. -/
theorem measurable_rationalLevelIntegral (g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    Measurable (fun f : ℚ≥0 → ℝ =>
      ∫⁻ a : ℝ, if 0 < (rationalPassageRightValue f a).toReal -
          (rationalPassageLeftValue f a).toReal then g (rationalLevelJumpData f a) else 0
        ∂(volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hpositive : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ |
      0 < (rationalPassageRightValue p.1 p.2).toReal -
        (rationalPassageLeftValue p.1 p.2).toReal} :=
    measurableSet_lt measurable_const measurable_rationalPassageJumpSize_joint
  have hjoint : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      if 0 < (rationalPassageRightValue p.1 p.2).toReal -
          (rationalPassageLeftValue p.1 p.2).toReal then
        g (rationalLevelJumpData p.1 p.2) else 0) :=
    Measurable.ite hpositive (hg.comp measurable_rationalLevelJumpData_joint) measurable_const
  exact Measurable.lintegral_prod_right' hjoint

/-- Any rational level strictly inside a path jump has that jump's time as its
rational passage time. -/
theorem rationalPassageTime_eq_of_crossing_jump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (t : ℝ≥0) (_ht : 0 < t) (a : ℝ)
    (ha_left : Function.leftLim x t < a) (ha_right : a < x t) :
    rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞) := by
  let τ := rationalPassageTime (fun q => x q) a
  have ht_le : (t : ℝ≥0∞) ≤ τ := by
    dsimp [τ, rationalPassageTime]
    apply le_iInf
    intro q
    by_cases hcross : a < x q
    · have hqt : t ≤ q := by
        by_contra hnot
        have hqt' : q < t := lt_of_not_ge hnot
        have hqleft : x q ≤ Function.leftLim x t := hx.le_leftLim hqt'
        exact (not_lt_of_ge (le_of_lt (hqleft.trans_lt ha_left))) hcross
      have hcast : (t : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hqt
      simpa [hcross] using hcast
    · simp [hcross]
  have hτ_le : τ ≤ (t : ℝ≥0∞) := by
    by_contra hnot
    have htτ : (t : ℝ≥0∞) < τ := lt_of_not_ge hnot
    by_cases htop : τ = ∞
    · have htR : (t : ℝ) < (t : ℝ) + 1 := by linarith
      obtain ⟨r, htr, hr⟩ := exists_rat_btwn htR
      have hr_nonneg : 0 ≤ r := by
        exact_mod_cast (NNReal.coe_nonneg t).trans_lt htr |>.le
      let q : ℚ≥0 := ⟨r, hr_nonneg⟩
      have hcross : a < x q := ha_right.trans_le (hx (by exact_mod_cast htr.le))
      have hτq : τ ≤ (q : ℝ≥0∞) := by
        dsimp [τ, rationalPassageTime]
        calc
          _ ≤ (if a < x q then (q : ℝ≥0∞) else ∞) := iInf_le _ q
          _ = (q : ℝ≥0∞) := by simp [hcross]
      rw [htop] at hτq
      have hq_ne_top : (q : ℝ≥0∞) ≠ ∞ := by
        change (↑(↑q : ℝ≥0) : ℝ≥0∞) ≠ ∞
        exact ENNReal.coe_ne_top
      exact hq_ne_top (le_antisymm le_top hτq)
    · have htR : (t : ℝ) < τ.toReal := by
        have hreal := (ENNReal.toReal_lt_toReal (by simp : (t : ℝ≥0∞) ≠ ∞) htop).2 htτ
        simpa using hreal
      obtain ⟨r, htr, hrτ⟩ := exists_rat_btwn htR
      have hr_nonneg : 0 ≤ r := by
        exact_mod_cast (NNReal.coe_nonneg t).trans_lt htr |>.le
      let q : ℚ≥0 := ⟨r, hr_nonneg⟩
      have hcross : a < x q := ha_right.trans_le (hx (by exact_mod_cast htr.le))
      have hτq : τ ≤ (q : ℝ≥0∞) := by
        dsimp [τ, rationalPassageTime]
        calc
          _ ≤ (if a < x q then (q : ℝ≥0∞) else ∞) := iInf_le _ q
          _ = (q : ℝ≥0∞) := by simp [hcross]
      have hqτreal : (q : ℝ) < τ.toReal := by simpa [q] using hrτ
      have hqτ : (q : ℝ≥0∞) < τ := by
        have hqτ' :=
          (ENNReal.ofReal_lt_iff_lt_toReal (by positivity : 0 ≤ (q : ℝ)) htop).2 hqτreal
        have hcoe : (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
          change (↑(↑q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ)
          rw [ENNReal.coe_nnreal_eq]
          congr 1
        rw [hcoe]
        exact hqτ'
      exact (not_lt_of_ge hτq) hqτ
  exact le_antisymm hτ_le ht_le

/-- A positive level cannot have zero passage time along a path right-continuous at the origin. -/
theorem rationalPassageTime_pos_of_level_pos (x : ℝ≥0 → ℝ)
    (h0 : x 0 = 0) (hcont : ContinuousWithinAt x (Set.Ici 0) 0)
    (a : ℝ) (ha : 0 < a) : 0 < rationalPassageTime (fun q => x q) a := by
  have hnear : ∀ᶠ u in 𝓝[Set.Ici (0 : ℝ≥0)] 0, x u < a :=
    hcont.eventually (Iio_mem_nhds (by simpa [h0] using ha))
  have hplain : ∀ᶠ u in 𝓝 (0 : ℝ≥0), u ∈ Set.Ici 0 → x u < a :=
    eventually_nhdsWithin_iff.mp hnear
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hplain
  let δ : ℝ≥0 := Real.toNNReal ε
  have hδ : 0 < δ := Real.toNNReal_pos.mpr hε
  by_contra hnot
  have hτzero : rationalPassageTime (fun q => x q) a = 0 :=
    le_antisymm (not_lt.mp hnot) bot_le
  have hτlt : rationalPassageTime (fun q => x q) a < (δ : ℝ≥0∞) := by
    rw [hτzero]
    exact_mod_cast hδ
  obtain ⟨q, hcross, hqδ⟩ :=
    (rationalPassageTime_lt_iff (fun q => x q) a δ).mp hτlt
  have hqnonneg : 0 ≤ (q : ℝ≥0) := bot_le
  have hdist : dist (q : ℝ≥0) 0 < ε := by
    have hδreal : (δ : ℝ) = ε := by
      exact Real.coe_toNNReal ε (le_of_lt hε)
    have hqδ' : (q : ℝ≥0) < δ := hqδ
    have hdistδ : dist (q : ℝ≥0) 0 < δ := by
      simpa [dist_zero_right] using hqδ'
    exact hdistδ.trans_eq hδreal
  have hq_lt : x q < a := hball hdist hqnonneg
  exact (not_lt_of_ge (le_of_lt hq_lt)) hcross
end LISPowerLaw.Proofs.Subordinator

end
