module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TagBranching.CellIntervals
public import LISPowerLaw.Proofs.TagBranching.Definitions
public import LISPowerLaw.Proofs.TagBranching.OutsideData

@[expose] public section


namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- On a living tagged cell, its length is the difference of the observed endpoints. -/
theorem taggedFragmentLength_eq_endpointWidth_of_active (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    taggedFragmentLength e t h =
      TagBranching.cellHi e t h - TagBranching.cellLo e t h := by
  have hwidth := TagBranching.cellLo_lt_cellHi_of_superlevel ht hh
  have hcell := TagBranching.cellOf_eq_Ioo_cellEndpoints ht hh
  change ((volume : Measure I) (taggedCell e t h)).toReal = _
  rw [← TagBranching.cellOf_eq_taggedCell, hcell, unitInterval.volume_Ioo]
  have hwidth' : sInf (TagBranching.cellOf e t h) <
      sSup (TagBranching.cellOf e t h) := by
    exact_mod_cast hwidth
  norm_num [ENNReal.toReal_ofReal, sub_nonneg.mpr hwidth.le]

/-- The data map whose comap is the one-tag past at height `h`. -/
noncomputable def oneTagPastDataMap {Ω : Type*} (e : Ω → C(I, ℝ)) (U : Ω → I)
    (h : ℝ) : Ω → (I → ℝ) × (Set.Ici (0 : ℚ) → I × I) :=
  fun ω => ((fun t : I => min (e ω t) h), fun q =>
    (sInf (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)),
      sSup (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h))))

/-- Rational cell widths strictly below `h` are visible in the second coordinate of the past. -/
theorem oneTagPastDataMap_width {Ω : Type*} (e : Ω → C(I, ℝ)) (U : Ω → I)
    (h : ℝ) (ω : Ω) (q : Set.Ici (0 : ℚ)) (hq : (q : ℝ) < h)
    (ht : U ω ∈ Set.Ioo (0 : I) 1) (hh : h < e ω (U ω)) :
    (((oneTagPastDataMap e U h ω).2 q).2 : ℝ) -
      (((oneTagPastDataMap e U h ω).2 q).1 : ℝ) =
        taggedFragmentLength (e ω) (U ω) (q : ℝ) := by
  have hqactive : (q : ℝ) < e ω (U ω) := hq.trans hh
  have hlen := taggedFragmentLength_eq_endpointWidth_of_active
    (e ω) (U ω) (q : ℝ) ht hqactive
  change ((sSup (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)) : I) : ℝ) -
      ((sInf (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)) : I) : ℝ) = _
  rw [min_eq_left hq.le, hlen]
  rfl

/-- A rational endpoint observation records the cell width whenever that level is below the
observation cut and the tag is alive there. -/
theorem oneTagPastDataMap_width_of_active {Ω : Type*} (e : Ω → C(I, ℝ)) (U : Ω → I)
    (h : ℝ) (ω : Ω) (q : Set.Ici (0 : ℚ)) (hq : (q : ℝ) < h)
    (ht : U ω ∈ Set.Ioo (0 : I) 1) (hqactive : (q : ℝ) < e ω (U ω)) :
    (((oneTagPastDataMap e U h ω).2 q).2 : ℝ) -
      (((oneTagPastDataMap e U h ω).2 q).1 : ℝ) =
        taggedFragmentLength (e ω) (U ω) (q : ℝ) := by
  have hlen := taggedFragmentLength_eq_endpointWidth_of_active
    (e ω) (U ω) (q : ℝ) ht hqactive
  change ((sSup (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)) : I) : ℝ) -
      ((sInf (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)) : I) : ℝ) = _
  rw [min_eq_left hq.le, hlen]
  rfl

abbrev OneTagPastData := (I → ℝ) × (Set.Ici (0 : ℚ) → I × I)

/-- The nonnegative width recorded at a rational level in one-tag past data. -/
noncomputable def oneTagPastDataLength (d : OneTagPastData) (q : Set.Ici (0 : ℚ)) : ℝ≥0∞ :=
  ENNReal.ofReal (max ((((d.2 q).2 : ℝ) - ((d.2 q).1 : ℝ))) 0)

/-- The supremum of observed rational cell lengths above a real height and below the cut. -/
noncomputable def oneTagPastLengthSup (h : ℝ) (z : OneTagPastData × ℝ) : ℝ≥0∞ :=
  ⨆ q : Set.Ici (0 : ℚ),
    if z.2 < (q : ℝ) ∧ (q : ℝ) < h then oneTagPastDataLength z.1 q else 0

/-- A measurable clock reconstructed from the rational cell widths in one-tag past data. -/
noncomputable def oneTagPastClock (h : ℝ) (d : OneTagPastData) : ℝ≥0∞ :=
  ∫⁻ s, (if 0 < s ∧ s ≤ h then
    if oneTagPastLengthSup h (d, s) = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (oneTagPastLengthSup h (d, s)).toReal)
    else 0) ∂(volume : Measure ℝ)

theorem measurable_oneTagPastClock (h : ℝ) : Measurable (oneTagPastClock h) := by
  classical
  have hdataLength (q : Set.Ici (0 : ℚ)) : Measurable fun d : OneTagPastData =>
      oneTagPastDataLength d q := by
    apply ENNReal.measurable_ofReal.comp
    have hp : Measurable fun d : OneTagPastData =>
        max ((((d.2 q).2 : ℝ) - ((d.2 q).1 : ℝ))) 0 := by fun_prop
    exact hp
  have hlength : Measurable fun z : OneTagPastData × ℝ => oneTagPastLengthSup h z := by
    apply Measurable.iSup
    intro q
    have hset : MeasurableSet {z : OneTagPastData × ℝ |
        z.2 < (q : ℝ) ∧ (q : ℝ) < h} := by
      by_cases hqh : (q : ℝ) < h
      · simpa [hqh] using (measurableSet_lt measurable_snd measurable_const)
      · simp [hqh]
    exact Measurable.ite hset (hdataLength q |>.comp measurable_fst) measurable_const
  have hkernel : Measurable fun z : OneTagPastData × ℝ =>
      if 0 < z.2 ∧ z.2 ≤ h then
        if oneTagPastLengthSup h z = 0 then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (oneTagPastLengthSup h z).toReal)
      else 0 := by
    have hset : MeasurableSet {z : OneTagPastData × ℝ | 0 < z.2 ∧ z.2 ≤ h} := by
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hzero : MeasurableSet {z : OneTagPastData × ℝ |
        oneTagPastLengthSup h z = 0} := measurableSet_eq_fun hlength measurable_const
    have hreal : Measurable fun z : OneTagPastData × ℝ =>
        1 / Real.sqrt (oneTagPastLengthSup h z).toReal := by
      exact measurable_const.div (Real.continuous_sqrt.measurable.comp
        (ENNReal.measurable_toReal.comp hlength))
    have hbase : Measurable fun z : OneTagPastData × ℝ =>
        if oneTagPastLengthSup h z = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal
          (1 / Real.sqrt (oneTagPastLengthSup h z).toReal) :=
      Measurable.ite hzero measurable_const (ENNReal.measurable_ofReal.comp hreal)
    exact Measurable.ite hset hbase measurable_const
  have hinter : Measurable fun d : OneTagPastData =>
      ∫⁻ s, (if 0 < s ∧ s ≤ h then
        if oneTagPastLengthSup h (d, s) = 0 then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (oneTagPastLengthSup h (d, s)).toReal)
        else 0) ∂(volume : Measure ℝ) := hkernel.lintegral_prod_right'
  exact hinter

/-- Rational observations recover the tagged fragment length at every level below the cut. -/
theorem oneTagPastLengthSup_eq_fragmentLength (e : C(I, ℝ)) (t : I) (h s : ℝ)
    (hs0 : 0 < s) (hsh : s < h) (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    oneTagPastLengthSup h (oneTagPastDataMap (fun _ : Unit => e)
      (fun _ : Unit => t) h (), s) = ENNReal.ofReal (taggedFragmentLength e t s) := by
  classical
  have hsactive : s < e t := hsh.trans hh
  have hlen_cont : Tendsto (fun x : ℝ => taggedFragmentLength e t x)
      (𝓝[>] s) (𝓝 (taggedFragmentLength e t s)) := by
    have hLo := TagBranching.tendsto_cellLo_from_above e t s ht hsactive
    have hHi := TagBranching.tendsto_cellHi_from_above e t s ht hsactive
    have hwidth : Tendsto (fun x : ℝ => TagBranching.cellHi e t x - TagBranching.cellLo e t x)
        (𝓝[>] s) (𝓝 (TagBranching.cellHi e t s - TagBranching.cellLo e t s)) := hHi.sub hLo
    have heq : (fun x : ℝ => taggedFragmentLength e t x) =ᶠ[𝓝[>] s]
        fun x => TagBranching.cellHi e t x - TagBranching.cellLo e t x := by
      filter_upwards [Ioo_mem_nhdsGT hsactive] with x hx
      exact taggedFragmentLength_eq_endpointWidth_of_active e t x ht hx.2
    have hlen_s := taggedFragmentLength_eq_endpointWidth_of_active e t s ht hsactive
    have hwidth' : Tendsto
        (fun x : ℝ => TagBranching.cellHi e t x - TagBranching.cellLo e t x)
        (𝓝[>] s) (𝓝 (taggedFragmentLength e t s)) := by
      simpa only [← hlen_s] using hwidth
    exact Tendsto.congr' heq.symm hwidth'
  have hofReal : Tendsto (fun x : ℝ => ENNReal.ofReal (taggedFragmentLength e t x))
      (𝓝[>] s) (𝓝 (ENNReal.ofReal (taggedFragmentLength e t s))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlen_cont
  let d := oneTagPastDataMap (fun _ : Unit => e) (fun _ : Unit => t) h ()
  change (⨆ q : Set.Ici (0 : ℚ),
    if s < (q : ℝ) ∧ (q : ℝ) < h then oneTagPastDataLength d q else 0) = _
  refine iSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
  · intro q
    by_cases hq : s < (q : ℝ) ∧ (q : ℝ) < h
    ·
      have hobs := oneTagPastDataMap_width (fun _ : Unit => e) (fun _ => t) h () q
        hq.2 ht hh
      have hqle : s ≤ (q : ℝ) := hq.1.le
      have hqnonneg : 0 ≤ taggedFragmentLength e t (q : ℝ) := ENNReal.toReal_nonneg
      have hlength_le := LISPowerLaw.taggedFragmentLength_antitone e t hqle
      simpa [d, oneTagPastLengthSup, oneTagPastDataLength, hq, hobs,
        max_eq_left hqnonneg] using ENNReal.ofReal_le_ofReal hlength_le
    · simp [hq]
  · intro b hb
    have heventually : ∀ᶠ x in 𝓝[>] s,
        b < ENNReal.ofReal (taggedFragmentLength e t x) :=
      hofReal.eventually (isOpen_Ioi.mem_nhds hb)
    have hboth : ∀ᶠ x in 𝓝[>] s,
        x ∈ Set.Ioo s h ∧ b < ENNReal.ofReal (taggedFragmentLength e t x) := by
      filter_upwards [Ioo_mem_nhdsGT hsh, heventually] with x hx hbx
      exact ⟨hx, hbx⟩
    obtain ⟨x, ⟨hx, hbx⟩⟩ := hboth.exists
    obtain ⟨q, hsq, hqx⟩ := exists_rat_btwn hx.1
    have hq0 : 0 ≤ (q : ℚ) := by exact_mod_cast hs0.le.trans hsq.le
    let qI : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
    have hq_lt_h : (qI : ℝ) < h := hqx.trans hx.2
    have hobs := oneTagPastDataMap_width (fun _ : Unit => e) (fun _ => t) h () qI
      hq_lt_h ht hh
    have hqnonneg : 0 ≤ taggedFragmentLength e t (qI : ℝ) := ENNReal.toReal_nonneg
    have hlengthmono := LISPowerLaw.taggedFragmentLength_antitone e t hqx.le
    have hqterm : b < oneTagPastDataLength d qI := by
      dsimp [d, oneTagPastDataLength]
      rw [hobs, max_eq_left hqnonneg]
      exact hbx.trans_le (ENNReal.ofReal_le_ofReal hlengthmono)
    refine ⟨qI, ?_⟩
    dsimp [d, oneTagPastLengthSup]
    split_ifs with hcond
    · exact hqterm
    · exact (hcond ⟨hsq, hq_lt_h⟩).elim

/-- Rational widths below a clock level `k` recover the tagged length even when the recorded
past was cut at a larger height. -/
theorem oneTagPastLengthSup_eq_fragmentLength_of_cut (e : C(I, ℝ)) (t : I)
    (H k s : ℝ) (hs0 : 0 < s) (hsk : s < k) (hkH : k ≤ H) (hkE : k < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    oneTagPastLengthSup k (oneTagPastDataMap (fun _ : Unit => e)
      (fun _ : Unit => t) H (), s) = ENNReal.ofReal (taggedFragmentLength e t s) := by
  classical
  have hsactive : s < e t := hsk.trans hkE
  have hlen_cont : Tendsto (fun x : ℝ => taggedFragmentLength e t x)
      (𝓝[>] s) (𝓝 (taggedFragmentLength e t s)) := by
    have hLo := TagBranching.tendsto_cellLo_from_above e t s ht hsactive
    have hHi := TagBranching.tendsto_cellHi_from_above e t s ht hsactive
    have hwidth : Tendsto (fun x : ℝ => TagBranching.cellHi e t x - TagBranching.cellLo e t x)
        (𝓝[>] s) (𝓝 (TagBranching.cellHi e t s - TagBranching.cellLo e t s)) := hHi.sub hLo
    have heq : (fun x : ℝ => taggedFragmentLength e t x) =ᶠ[𝓝[>] s]
        fun x => TagBranching.cellHi e t x - TagBranching.cellLo e t x := by
      filter_upwards [Ioo_mem_nhdsGT hsactive] with x hx
      exact taggedFragmentLength_eq_endpointWidth_of_active e t x ht hx.2
    have hlen_s := taggedFragmentLength_eq_endpointWidth_of_active e t s ht hsactive
    have hwidth' : Tendsto
        (fun x : ℝ => TagBranching.cellHi e t x - TagBranching.cellLo e t x)
        (𝓝[>] s) (𝓝 (taggedFragmentLength e t s)) := by
      simpa only [← hlen_s] using hwidth
    exact Tendsto.congr' heq.symm hwidth'
  have hofReal : Tendsto (fun x : ℝ => ENNReal.ofReal (taggedFragmentLength e t x))
      (𝓝[>] s) (𝓝 (ENNReal.ofReal (taggedFragmentLength e t s))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlen_cont
  let d := oneTagPastDataMap (fun _ : Unit => e) (fun _ : Unit => t) H ()
  change (⨆ q : Set.Ici (0 : ℚ),
    if s < (q : ℝ) ∧ (q : ℝ) < k then oneTagPastDataLength d q else 0) = _
  refine iSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
  · intro q
    by_cases hq : s < (q : ℝ) ∧ (q : ℝ) < k
    · have hqH : (q : ℝ) < H := lt_of_lt_of_le hq.2 hkH
      have hqE : (q : ℝ) < e t := hq.2.trans hkE
      have hobs := oneTagPastDataMap_width_of_active
        (fun _ : Unit => e) (fun _ => t) H () q hqH ht hqE
      have hqnonneg : 0 ≤ taggedFragmentLength e t (q : ℝ) := ENNReal.toReal_nonneg
      have hlength_le := LISPowerLaw.taggedFragmentLength_antitone e t hq.1.le
      simpa [d, oneTagPastLengthSup, oneTagPastDataLength, hq, hobs,
        max_eq_left hqnonneg] using ENNReal.ofReal_le_ofReal hlength_le
    · simp [hq]
  · intro b hb
    have heventually : ∀ᶠ x in 𝓝[>] s,
        b < ENNReal.ofReal (taggedFragmentLength e t x) := hofReal.eventually
          (isOpen_Ioi.mem_nhds hb)
    have hboth : ∀ᶠ x in 𝓝[>] s,
        x ∈ Set.Ioo s k ∧ b < ENNReal.ofReal (taggedFragmentLength e t x) := by
      filter_upwards [Ioo_mem_nhdsGT hsk, heventually] with x hx hbx
      exact ⟨hx, hbx⟩
    obtain ⟨x, ⟨hx, hbx⟩⟩ := hboth.exists
    obtain ⟨q, hsq, hqx⟩ := exists_rat_btwn hx.1
    have hq0 : 0 ≤ (q : ℚ) := by exact_mod_cast hs0.le.trans hsq.le
    let qI : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
    have hq_lt_k : (qI : ℝ) < k := hqx.trans hx.2
    have hq_lt_H : (qI : ℝ) < H := lt_of_lt_of_le hq_lt_k hkH
    have hq_lt_E : (qI : ℝ) < e t := hq_lt_k.trans hkE
    have hobs := oneTagPastDataMap_width_of_active
      (fun _ : Unit => e) (fun _ => t) H () qI hq_lt_H ht hq_lt_E
    have hqnonneg : 0 ≤ taggedFragmentLength e t (qI : ℝ) := ENNReal.toReal_nonneg
    have hlengthmono := LISPowerLaw.taggedFragmentLength_antitone e t hqx.le
    have hqterm : b < oneTagPastDataLength d qI := by
      dsimp [d, oneTagPastDataLength]
      rw [hobs, max_eq_left hqnonneg]
      exact hbx.trans_le (ENNReal.ofReal_le_ofReal hlengthmono)
    refine ⟨qI, ?_⟩
    dsimp [d, oneTagPastLengthSup]
    split_ifs with hcond
    · exact hqterm
    · exact (hcond ⟨hsq, hq_lt_k⟩).elim

/-- Below an active cut, the observable clock reconstructed from rational widths is the tagged
Lamperti clock. -/
theorem oneTagPastClock_eq_taggedLampertiClock_of_active (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hh0 : 0 ≤ h) (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    oneTagPastClock h (oneTagPastDataMap (fun _ : Unit => e)
      (fun _ : Unit => t) h ()) = taggedLampertiClock e t ⟨h, hh0⟩ := by
  have hnot : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ h := by
    simp [ae_iff, measure_singleton]
  have hkernel : (fun s : ℝ =>
      if 0 < s ∧ s ≤ h then
        if oneTagPastLengthSup h
            (oneTagPastDataMap (fun _ : Unit => e) (fun _ : Unit => t) h (), s) = 0
        then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (oneTagPastLengthSup h
            (oneTagPastDataMap (fun _ : Unit => e) (fun _ : Unit => t) h (), s)).toReal)
      else 0) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) h).indicator (fun s =>
        if taggedFragmentLength e t s = 0 then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t s))) := by
    filter_upwards [hnot] with s hs
    by_cases hsin : s ∈ Set.Ioc (0 : ℝ) h
    · have hsh : s < h := lt_of_le_of_ne hsin.2 hs
      have hcond : 0 < s ∧ s ≤ h := by
        simpa only [Set.mem_Ioc] using hsin
      have hlenSup := oneTagPastLengthSup_eq_fragmentLength e t h s hsin.1 hsh ht hh
      have hlenpos : 0 < taggedFragmentLength e t s := by
        rw [taggedFragmentLength_eq_endpointWidth_of_active e t s ht (hsh.trans hh)]
        exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht (hsh.trans hh))
      have hLne : taggedFragmentLength e t s ≠ 0 := ne_of_gt hlenpos
      have hLnotle : ¬ taggedFragmentLength e t s ≤ 0 := not_le_of_gt hlenpos
      simp [hsin, hcond, hlenSup, hlenpos, ENNReal.toReal_ofReal hlenpos.le]
      simp only [ite_eq_right hLnotle, ite_eq_right hLne]
    · have hcond : ¬ (0 < s ∧ s ≤ h) := by
        simpa only [Set.mem_Ioc] using hsin
      simp [hsin, hcond]
  rw [oneTagPastClock, taggedLampertiClock, ← lintegral_indicator (measurableSet_Ioc)]
  exact lintegral_congr_ae hkernel

/-- The clock at `k` can be reconstructed from a past recorded at any later cut `H`. -/
theorem oneTagPastClock_eq_taggedLampertiClock_of_cut (e : C(I, ℝ)) (t : I)
    (H k : ℝ) (hk0 : 0 ≤ k) (hkH : k ≤ H) (hkE : k < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    oneTagPastClock k (oneTagPastDataMap (fun _ : Unit => e)
      (fun _ : Unit => t) H ()) = taggedLampertiClock e t ⟨k, hk0⟩ := by
  have hnot : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ k := by
    simp [ae_iff, measure_singleton]
  have hkernel : (fun s : ℝ =>
      if 0 < s ∧ s ≤ k then
        if oneTagPastLengthSup k
            (oneTagPastDataMap (fun _ : Unit => e) (fun _ : Unit => t) H (), s) = 0
        then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (oneTagPastLengthSup k
            (oneTagPastDataMap (fun _ : Unit => e) (fun _ : Unit => t) H (), s)).toReal)
      else 0) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) k).indicator (fun s =>
        if taggedFragmentLength e t s = 0 then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t s))) := by
    filter_upwards [hnot] with s hs
    by_cases hsin : s ∈ Set.Ioc (0 : ℝ) k
    · have hsk : s < k := lt_of_le_of_ne hsin.2 hs
      have hcond : 0 < s ∧ s ≤ k := by simpa only [Set.mem_Ioc] using hsin
      have hlenSup := oneTagPastLengthSup_eq_fragmentLength_of_cut
        e t H k s hsin.1 hsk hkH hkE ht
      have hlenpos : 0 < taggedFragmentLength e t s := by
        rw [taggedFragmentLength_eq_endpointWidth_of_active e t s ht (hsk.trans hkE)]
        exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht (hsk.trans hkE))
      have hLne : taggedFragmentLength e t s ≠ 0 := ne_of_gt hlenpos
      have hLnotle : ¬ taggedFragmentLength e t s ≤ 0 := not_le_of_gt hlenpos
      simp [hsin, hcond, hlenSup, hlenpos, ENNReal.toReal_ofReal hlenpos.le]
      simp only [ite_eq_right hLnotle, ite_eq_right hLne]
    · have hcond : ¬ (0 < s ∧ s ≤ k) := by simpa only [Set.mem_Ioc] using hsin
      simp [hsin, hcond]
  rw [oneTagPastClock, taggedLampertiClock, ← lintegral_indicator (measurableSet_Ioc)]
  exact lintegral_congr_ae hkernel
/-- The tagged clock is finite before the tagged component dies. -/
theorem taggedLampertiClock_ne_top_of_active (e : C(I, ℝ)) (t : I) {h : ℝ}
    (hh0 : 0 ≤ h) (hh : h < e t) (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiClock e t ⟨h, hh0⟩ ≠ ⊤ := by
  by_cases hzero : h = 0
  · subst h
    simp [taggedLampertiClock]
  have hpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hzero)
  have hFpos : 0 < taggedFragmentLength e t h := by
    rw [taggedFragmentLength_eq_endpointWidth_of_active e t h ht hh]
    exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht hh)
  let f : ℝ → ℝ≥0∞ := fun r =>
    if taggedFragmentLength e t r = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))
  have hFm : Measurable (taggedFragmentLength e t) :=
    (LISPowerLaw.taggedFragmentLength_antitone e t).measurable
  have hf : Measurable f := by
    have hsqrt : Measurable (fun r : ℝ => Real.sqrt (taggedFragmentLength e t r)) :=
      hFm.sqrt
    have hinv : Measurable (fun r : ℝ => 1 / Real.sqrt (taggedFragmentLength e t r)) :=
      measurable_const.div hsqrt
    dsimp [f]
    exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp hinv)
  let c : ℝ≥0 := ⟨1 / Real.sqrt (taggedFragmentLength e t h),
    le_of_lt (one_div_pos.mpr (Real.sqrt_pos.mpr hFpos))⟩
  have hc : (c : ℝ) = 1 / Real.sqrt (taggedFragmentLength e t h) := rfl
  have hbdd : ∀ r ∈ Set.Ioc (0 : ℝ) h, f r ≤ c := by
    intro r hr
    have hFr : taggedFragmentLength e t h ≤ taggedFragmentLength e t r :=
      LISPowerLaw.taggedFragmentLength_antitone e t hr.2
    have hFrpos : 0 < taggedFragmentLength e t r := lt_of_lt_of_le hFpos hFr
    have hinv : 1 / Real.sqrt (taggedFragmentLength e t r) ≤
        1 / Real.sqrt (taggedFragmentLength e t h) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hFpos) (Real.sqrt_le_sqrt hFr)
    have hrne : taggedFragmentLength e t r ≠ 0 := ne_of_gt hFrpos
    change (if taggedFragmentLength e t r = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))) ≤ _
    simp only [ite_eq_right hrne]
    calc
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r)) ≤
          ENNReal.ofReal (c : ℝ) := by rw [hc]; exact ENNReal.ofReal_le_ofReal hinv
      _ = (c : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
  have hfinite : ∫⁻ r in Set.Ioc (0 : ℝ) h, f r ∂volume < ⊤ :=
    setLIntegral_lt_top_of_le_nnreal
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) ⟨c, hbdd⟩
  change (∫⁻ r in Set.Ioc (0 : ℝ) h, f r ∂volume) ≠ ⊤
  exact ne_of_lt hfinite

/-- The tagged Lamperti clock is monotone in its height. -/
theorem taggedLampertiClock_mono_tlaw (e : C(I, ℝ)) (t : I)
    {a b : Set.Ici (0 : ℝ)} (hab : (a : ℝ) ≤ b) :
    taggedLampertiClock e t a ≤ taggedLampertiClock e t b := by
  unfold taggedLampertiClock
  apply lintegral_mono_set
  exact Set.Ioc_subset_Ioc_right hab

/-- Splitting the tagged clock integral at an intermediate height. -/
theorem taggedLampertiClock_add_tlaw (e : C(I, ℝ)) (t : I) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    taggedLampertiClock e t ⟨b, le_trans ha hab⟩ =
      taggedLampertiClock e t ⟨a, ha⟩ +
        ∫⁻ r in Set.Ioc a b,
          (if taggedFragmentLength e t r = 0 then ⊤ else
            ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))) ∂volume := by
  have hsets : Set.Ioc (0 : ℝ) b = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b := by
    ext r
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hr0, hrb⟩
      by_cases hra : r ≤ a
      · exact Or.inl ⟨hr0, hra⟩
      · exact Or.inr ⟨lt_of_not_ge hra, hrb⟩
    · rintro (⟨hr0, hra⟩ | ⟨hra, hrb⟩)
      · exact ⟨hr0, le_trans hra hab⟩
      · exact ⟨lt_of_le_of_lt ha hra, hrb⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a b) := by
    refine Set.disjoint_left.mpr ?_
    intro r hr₁ hr₂
    exact (not_lt_of_ge hr₁.2) hr₂.1
  unfold taggedLampertiClock
  rw [hsets, lintegral_union measurableSet_Ioc hdisj]

/-- The tagged clock is strictly increasing before the tagged component dies. -/
theorem taggedLampertiClock_strict_of_active (e : C(I, ℝ)) (t : I)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiClock e t ⟨a, ha⟩ <
      taggedLampertiClock e t ⟨b, le_trans ha hab.le⟩ := by
  let f : ℝ → ℝ≥0∞ := fun r =>
    if taggedFragmentLength e t r = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))
  have hFm : Measurable (taggedFragmentLength e t) :=
    (LISPowerLaw.taggedFragmentLength_antitone e t).measurable
  have hf : Measurable f := by
    have hsqrt : Measurable (fun r : ℝ => Real.sqrt (taggedFragmentLength e t r)) :=
      hFm.sqrt
    have hinv : Measurable (fun r : ℝ => 1 / Real.sqrt (taggedFragmentLength e t r)) :=
      measurable_const.div hsqrt
    dsimp [f]
    exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp hinv)
  have hpositive : 0 < ∫⁻ r in Set.Ioc a b, f r ∂volume := by
    rw [setLIntegral_pos_iff hf]
    have hsubset : Set.Ioc a b ⊆ Function.support f ∩ Set.Ioc a b := by
      intro r hr
      refine ⟨?_, hr⟩
      rw [Function.mem_support]
      have hrpos : 0 < taggedFragmentLength e t r := by
        rw [taggedFragmentLength_eq_endpointWidth_of_active e t r ht (lt_of_le_of_lt hr.2 hb)]
        exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht
          (lt_of_le_of_lt hr.2 hb))
      have hrne : taggedFragmentLength e t r ≠ 0 := ne_of_gt hrpos
      change f r ≠ 0
      simp only [f, ite_eq_right hrne]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      exact one_div_pos.mpr (Real.sqrt_pos.mpr hrpos)
    apply lt_of_lt_of_le ?_ (measure_mono hsubset)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hsets : Set.Ioc (0 : ℝ) b = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b := by
    ext r
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hr0, hrb⟩
      by_cases hra : r ≤ a
      · exact Or.inl ⟨hr0, hra⟩
      · exact Or.inr ⟨lt_of_not_ge hra, hrb⟩
    · rintro (⟨hr0, hra⟩ | ⟨hra, hrb⟩)
      · exact ⟨hr0, le_trans hra hab.le⟩
      · exact ⟨lt_of_le_of_lt ha hra, hrb⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a b) := by
    refine Set.disjoint_left.mpr ?_
    intro r hr₁ hr₂
    exact (not_lt_of_ge hr₁.2) hr₂.1
  have hsplit : taggedLampertiClock e t ⟨b, le_trans ha hab.le⟩ =
      taggedLampertiClock e t ⟨a, ha⟩ + ∫⁻ r in Set.Ioc a b, f r ∂volume := by
    unfold taggedLampertiClock
    rw [hsets, lintegral_union measurableSet_Ioc hdisj]
  have hfinite := taggedLampertiClock_ne_top_of_active e t ha (lt_trans hab hb) ht
  rw [hsplit]
  exact ENNReal.lt_add_right hfinite hpositive.ne'

/-- At an active height the clock cannot jump immediately to the right. -/
theorem taggedLampertiClock_right_near (e : C(I, ℝ)) (t : I) (h H : ℝ)
    (hh0 : 0 ≤ h) (hhH : h < H) (hHE : H < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) (v : ℝ≥0∞)
    (hcv : taggedLampertiClock e t ⟨h, hh0⟩ < v) :
    ∃ δ > 0, ∀ x : ℝ, ∀ hx : h ≤ x, x ≤ h + δ →
      taggedLampertiClock e t ⟨x, le_trans hh0 hx⟩ < v := by
  have hCne := taggedLampertiClock_ne_top_of_active e t hh0 (lt_trans hhH hHE) ht
  have hFpos : 0 < taggedFragmentLength e t H := by
    rw [taggedFragmentLength_eq_endpointWidth_of_active e t H ht hHE]
    exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht hHE)
  let K : ℝ := 1 / Real.sqrt (taggedFragmentLength e t H)
  have hK : 0 < K := by
    dsimp [K]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hFpos)
  have hbound (x : ℝ) (hx : h ≤ x) (hxH : x ≤ H) :
      taggedLampertiClock e t ⟨x, le_trans hh0 hx⟩ ≤
        taggedLampertiClock e t ⟨h, hh0⟩ + ENNReal.ofReal (K * (x - h)) := by
    let f : ℝ → ℝ≥0∞ := fun r =>
      if taggedFragmentLength e t r = 0 then ⊤ else
        ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))
    have hFm : Measurable (taggedFragmentLength e t) :=
      (LISPowerLaw.taggedFragmentLength_antitone e t).measurable
    have hf : Measurable f := by
      have hsqrt : Measurable (fun r : ℝ => Real.sqrt (taggedFragmentLength e t r)) :=
        hFm.sqrt
      have hinv : Measurable (fun r : ℝ => 1 / Real.sqrt (taggedFragmentLength e t r)) :=
        measurable_const.div hsqrt
      dsimp [f]
      exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
        measurable_const (ENNReal.measurable_ofReal.comp hinv)
    have hIle : ∫⁻ r in Set.Ioc h x, f r ∂volume ≤
        ENNReal.ofReal (K * (x - h)) := by
      calc
        ∫⁻ r in Set.Ioc h x, f r ∂volume ≤
            ∫⁻ r in Set.Ioc h x, ENNReal.ofReal K ∂volume :=
          setLIntegral_mono measurable_const (by
            intro r hr
            have hrH : r ≤ H := hr.2.trans hxH
            have hFr : taggedFragmentLength e t H ≤ taggedFragmentLength e t r :=
              LISPowerLaw.taggedFragmentLength_antitone e t hrH
            have hrpos : 0 < taggedFragmentLength e t r := lt_of_lt_of_le hFpos hFr
            have hratio : 1 / Real.sqrt (taggedFragmentLength e t r) ≤ K := by
              dsimp [K]
              exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hFpos)
                (Real.sqrt_le_sqrt hFr)
            have hrne : taggedFragmentLength e t r ≠ 0 := ne_of_gt hrpos
            change (if taggedFragmentLength e t r = 0 then ⊤ else
              ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))) ≤ _
            simp only [ite_eq_right hrne]
            exact ENNReal.ofReal_le_ofReal hratio)
        _ = ENNReal.ofReal (K * (x - h)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hK.le]
    rw [taggedLampertiClock_add_tlaw e t hh0 hx]
    calc
      taggedLampertiClock e t ⟨h, hh0⟩ + ∫⁻ r in Set.Ioc h x, f r ∂volume =
          (∫⁻ r in Set.Ioc h x, f r ∂volume) + taggedLampertiClock e t ⟨h, hh0⟩ := by
            rw [add_comm]
      _ ≤ ENNReal.ofReal (K * (x - h)) + taggedLampertiClock e t ⟨h, hh0⟩ :=
        add_le_add_left hIle _
      _ = taggedLampertiClock e t ⟨h, hh0⟩ + ENNReal.ofReal (K * (x - h)) := by
        rw [add_comm]
  by_cases hv : v = ⊤
  · subst v
    refine ⟨(H - h) / 2, by linarith, ?_⟩
    intro x hx hxδ
    have hxH : x < H := by linarith
    have hfinite := taggedLampertiClock_ne_top_of_active e t
      (le_trans hh0 hx) (lt_trans hxH hHE) ht
    exact lt_top_iff_ne_top.mpr hfinite
  · have hreal : (taggedLampertiClock e t ⟨h, hh0⟩).toReal < v.toReal :=
      (ENNReal.toReal_lt_toReal hCne hv).2 hcv
    let δ := min ((v.toReal - (taggedLampertiClock e t ⟨h, hh0⟩).toReal) / (2 * K))
      ((H - h) / 2)
    have hδ : 0 < δ := by
      dsimp [δ]
      apply lt_min
      · exact div_pos (sub_pos.mpr hreal) (by linarith [hK])
      · linarith
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxδ
    have hδH : δ ≤ (H - h) / 2 := min_le_right _ _
    have hxH : x < H := by linarith
    have hx0 : 0 ≤ x := le_trans hh0 hx
    have hXne := taggedLampertiClock_ne_top_of_active e t hx0 (lt_trans hxH hHE) ht
    have hle := hbound x hx (le_of_lt hxH)
    have hRne : taggedLampertiClock e t ⟨h, hh0⟩ + ENNReal.ofReal (K * (x - h)) ≠ ⊤ := by
      exact ENNReal.add_ne_top.mpr ⟨hCne, ENNReal.ofReal_ne_top⟩
    have hreal_le := ENNReal.toReal_mono hRne hle
    rw [ENNReal.toReal_add hCne (ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal
      (mul_nonneg (le_of_lt hK) (sub_nonneg.mpr hx))] at hreal_le
    have hgap : K * (x - h) ≤ K * δ := by
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hK)
    have hδgap : δ ≤
        (v.toReal - (taggedLampertiClock e t ⟨h, hh0⟩).toReal) / (2 * K) :=
      min_le_left _ _
    have hsmall : (taggedLampertiClock e t ⟨h, hh0⟩).toReal + K * δ < v.toReal := by
      have hkpos : 0 < 2 * K := by linarith
      have hprod0 : δ * (2 * K) ≤
          v.toReal - (taggedLampertiClock e t ⟨h, hh0⟩).toReal :=
        (le_div_iff₀ hkpos).mp hδgap
      have hprod : (2 * K) * δ ≤
          v.toReal - (taggedLampertiClock e t ⟨h, hh0⟩).toReal := by
        nlinarith [hprod0]
      nlinarith
    have hrealX : (taggedLampertiClock e t ⟨x, hx0⟩).toReal < v.toReal := by
      linarith
    exact (ENNReal.toReal_lt_toReal hXne hv).1 hrealX

/-- Every level strictly below an active clock value is crossed before the height. -/
theorem taggedLampertiClock_left_near (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hh0 : 0 < h) (hh : h < e t) (ht : t ∈ Set.Ioo (0 : I) 1)
    (v : ℝ≥0∞) (hvh : v < taggedLampertiClock e t ⟨h, le_of_lt hh0⟩) :
    ∃ δ > 0, ∀ x : ℝ, ∀ hx0 : 0 ≤ x, h - δ ≤ x → x ≤ h →
      v < taggedLampertiClock e t ⟨x, hx0⟩ := by
  have hCne := taggedLampertiClock_ne_top_of_active e t hh0.le hh ht
  have hFpos : 0 < taggedFragmentLength e t h := by
    rw [taggedFragmentLength_eq_endpointWidth_of_active e t h ht hh]
    exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht hh)
  have hvne : v ≠ ⊤ := ne_of_lt (hvh.trans (lt_top_iff_ne_top.mpr hCne))
  have hreal : v.toReal <
      (taggedLampertiClock e t ⟨h, le_of_lt hh0⟩).toReal :=
    (ENNReal.toReal_lt_toReal hvne hCne).2 hvh
  let K : ℝ := 1 / Real.sqrt (taggedFragmentLength e t h)
  have hK : 0 < K := by
    dsimp [K]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hFpos)
  have hbound (x : ℝ) (hx0 : 0 ≤ x) (hxh : x ≤ h) :
      taggedLampertiClock e t ⟨h, le_of_lt hh0⟩ ≤
        taggedLampertiClock e t ⟨x, hx0⟩ + ENNReal.ofReal (K * (h - x)) := by
    let f : ℝ → ℝ≥0∞ := fun r =>
      if taggedFragmentLength e t r = 0 then ⊤ else
        ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))
    have hIle : ∫⁻ r in Set.Ioc x h, f r ∂volume ≤
        ENNReal.ofReal (K * (h - x)) := by
      calc
        ∫⁻ r in Set.Ioc x h, f r ∂volume ≤
            ∫⁻ r in Set.Ioc x h, ENNReal.ofReal K ∂volume :=
          setLIntegral_mono measurable_const (by
            intro r hr
            have hrpos : 0 < taggedFragmentLength e t r := by
              have hFr := LISPowerLaw.taggedFragmentLength_antitone e t hr.2
              exact lt_of_lt_of_le hFpos hFr
            have hFr := LISPowerLaw.taggedFragmentLength_antitone e t hr.2
            have hratio : 1 / Real.sqrt (taggedFragmentLength e t r) ≤ K := by
              dsimp [K]
              exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hFpos)
                (Real.sqrt_le_sqrt hFr)
            simp only [f, ite_eq_right (ne_of_gt hrpos)]
            exact ENNReal.ofReal_le_ofReal hratio)
        _ = ENNReal.ofReal (K * (h - x)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hK.le]
    rw [taggedLampertiClock_add_tlaw e t hx0 hxh]
    calc
      taggedLampertiClock e t ⟨x, hx0⟩ +
          ∫⁻ r in Set.Ioc x h,
            (if taggedFragmentLength e t r = 0 then ⊤ else
              ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))) ∂volume =
          (∫⁻ r in Set.Ioc x h, f r ∂volume) +
            taggedLampertiClock e t ⟨x, hx0⟩ := by
              simp only [f, add_comm]
      _ ≤ ENNReal.ofReal (K * (h - x)) + taggedLampertiClock e t ⟨x, hx0⟩ :=
        add_le_add_left hIle _
      _ = taggedLampertiClock e t ⟨x, hx0⟩ + ENNReal.ofReal (K * (h - x)) := by
        rw [add_comm]
  let δ := min (( (taggedLampertiClock e t ⟨h, le_of_lt hh0⟩).toReal - v.toReal) / (2 * K))
    (h / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · exact div_pos (sub_pos.mpr hreal) (by linarith [hK])
    · linarith
  refine ⟨δ, hδ, ?_⟩
  intro x hx0 hxlow hxhigh
  have hδgap : δ ≤
      ((taggedLampertiClock e t ⟨h, le_of_lt hh0⟩).toReal - v.toReal) / (2 * K) :=
    min_le_left _ _
  have hδh : δ ≤ h / 2 := min_le_right _ _
  have hXne := taggedLampertiClock_ne_top_of_active e t hx0
    (lt_of_le_of_lt hxhigh hh) ht
  have hRne : taggedLampertiClock e t ⟨x, hx0⟩ + ENNReal.ofReal (K * (h - x)) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨hXne, ENNReal.ofReal_ne_top⟩
  have hle := hbound x hx0 hxhigh
  have hreal_le := ENNReal.toReal_mono hRne hle
  rw [ENNReal.toReal_add hXne (ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal
    (mul_nonneg (le_of_lt hK) (sub_nonneg.mpr hxhigh))] at hreal_le
  have hprod0 : δ * (2 * K) ≤
      (taggedLampertiClock e t ⟨h, le_of_lt hh0⟩).toReal - v.toReal :=
    (le_div_iff₀ (by linarith [hK])).mp hδgap
  have hprod : (2 * K) * δ ≤
      (taggedLampertiClock e t ⟨h, le_of_lt hh0⟩).toReal - v.toReal := by
    nlinarith [hprod0]
  have hgap : K * (h - x) ≤ K * δ :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hK)
  have hsmall : v.toReal <
      (taggedLampertiClock e t ⟨h, le_of_lt hh0⟩).toReal - K * δ := by
    nlinarith
  have hrealX : v.toReal < (taggedLampertiClock e t ⟨x, hx0⟩).toReal := by
    linarith
  exact (ENNReal.toReal_lt_toReal hvne hXne).1 hrealX

end LISPowerLaw.Proofs.TaggedLaw

end
