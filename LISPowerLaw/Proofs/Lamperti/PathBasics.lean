module

public import LISPowerLaw.Proofs.Lamperti.ClockProperties

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The right inverse of the Lamperti clock at zero has infimum zero. -/
theorem inverse_clock_zero (hF : IsLampertiPath F H) :
    sInf {h : ℝ | ∃ hh : 0 ≤ h, (0 : ℝ≥0∞) < clockOf F ⟨h, hh⟩} = 0 := by
  let S : Set ℝ :=
    {h : ℝ | ∃ hh : 0 ≤ h, (0 : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have hnonempty : S.Nonempty := by
    let t : ℝ := H / 2
    have htpos : 0 < t := half_pos hF.pos_H
    have htH : t < H := half_lt_self hF.pos_H
    refine ⟨t, ?_⟩
    exact ⟨le_of_lt htpos, clockOf_pos_of_pos hF (le_of_lt htpos) htH htpos⟩
  have hlower : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    exact hx.choose
  have hnonneg : 0 ≤ sInf S := le_csInf hnonempty hlower
  apply le_antisymm
  · by_contra hnot
    have hpos : 0 < sInf S := lt_of_not_ge hnot
    let t : ℝ := min (sInf S / 2) (H / 2)
    have htpos : 0 < t := lt_min (half_pos hpos) (half_pos hF.pos_H)
    have htH : t < H :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hF.pos_H)
    have htmem : t ∈ S :=
      ⟨le_of_lt htpos, clockOf_pos_of_pos hF (le_of_lt htpos) htH htpos⟩
    have hle : sInf S ≤ t := csInf_le ⟨0, hlower⟩ htmem
    have htlt : t < sInf S :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hpos)
    exact (not_lt_of_ge hle) htlt
  · exact hnonneg

/-- The Lamperti path starts at zero in transformed coordinates. -/
theorem xiOf_zero (hF : IsLampertiPath F H) : xiOf F 0 = 0 := by
  let S : Set ℝ :=
    {h : ℝ | ∃ hh : 0 ≤ h, (0 : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have hinf : sInf S = 0 := by
    exact inverse_clock_zero hF
  unfold xiOf
  simp [S, hinf, hF.zero]

/-- Every finite clock time has a nonempty inverse threshold set. -/
theorem inverse_clock_nonempty (hF : IsLampertiPath F H) (u : ℝ≥0) :
    {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}.Nonempty := by
  let t : ℝ := H + 1
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hF.pos_H]
  have htH : H < t := by dsimp [t]; linarith
  refine ⟨t, ?_⟩
  have hclock : (u : ℝ≥0∞) < clockOf F ⟨t, ht0⟩ := by
    rw [clockOf_eq_top_of_gt hF ht0 htH]
    exact ENNReal.coe_lt_top
  exact ⟨ht0, hclock⟩

/-- The inverse threshold set is bounded below by zero. -/
theorem inverse_clock_nonneg (hF : IsLampertiPath F H) (u : ℝ≥0) :
    0 ≤ sInf {h : ℝ | ∃ hh : 0 ≤ h,
      (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} :=
  le_csInf (inverse_clock_nonempty hF u) fun _ hx => hx.choose

/-- The inverse lies before extinction exactly when the threshold is crossed
at some point before extinction. -/
theorem inverse_clock_lt_H_iff (hF : IsLampertiPath F H) (u : ℝ≥0) :
    sInf {h : ℝ | ∃ hh : 0 ≤ h,
      (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} < H ↔
    ∃ h, ∃ hh : 0 ≤ h, h < H ∧
      (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩ := by
  let S : Set ℝ := {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  change sInf S < H ↔ ∃ h, ∃ hh : 0 ≤ h, h < H ∧
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩
  have hbelow : BddBelow S := ⟨0, fun _ hx => hx.choose⟩
  have hne : S.Nonempty := inverse_clock_nonempty hF u
  rw [csInf_lt_iff hbelow hne]
  constructor
  · rintro ⟨h, hx, hH⟩
    exact ⟨h, hx.choose, hH, hx.choose_spec⟩
  · rintro ⟨h, hh, hH, hclock⟩
    exact ⟨h, ⟨hh, hclock⟩, hH⟩

/-- Finiteness of the Lamperti transform is equivalent to crossing the clock
threshold before extinction. -/
theorem xiOf_ne_top_iff (hF : IsLampertiPath F H) (u : ℝ≥0) :
    xiOf F u ≠ ⊤ ↔
      ∃ h, ∃ hh : 0 ≤ h, h < H ∧
        (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩ := by
  let hstar : ℝ := sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have hstar_nonneg : 0 ≤ hstar := by
    exact inverse_clock_nonneg hF u
  have hxi : xiOf F u ≠ ⊤ ↔ F hstar ≠ 0 := by
    unfold xiOf
    simp [hstar]
  have hFpos : F hstar ≠ 0 ↔ 0 < F hstar := by
    constructor
    · intro hn
      exact lt_of_le_of_ne (hF.nonneg hstar) (Ne.symm hn)
    · exact ne_of_gt
  rw [hxi, hFpos, (hF.pos_iff hstar hstar_nonneg)]
  exact inverse_clock_lt_H_iff hF u

/-- Increasing the clock threshold moves its right inverse to the right. -/
theorem inverse_clock_mono (hF : IsLampertiPath F H) {u v : ℝ≥0}
    (huv : u ≤ v) :
    sInf {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} ≤
      sInf {h : ℝ | ∃ hh : 0 ≤ h, (v : ℝ≥0∞) < clockOf F ⟨h, hh⟩} := by
  let Su : Set ℝ := {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  let Sv : Set ℝ := {h : ℝ | ∃ hh : 0 ≤ h,
    (v : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have hsubset : Sv ⊆ Su := by
    intro h hh
    rcases hh with ⟨hh0, hclock⟩
    exact ⟨hh0, lt_of_le_of_lt (ENNReal.coe_le_coe.mpr huv) hclock⟩
  have hbelow : BddBelow Su := ⟨0, fun _ hh => hh.choose⟩
  have hne : Sv.Nonempty := inverse_clock_nonempty hF v
  change sInf Su ≤ sInf Sv
  apply le_csInf hne
  intro h hh
  exact csInf_le hbelow (hsubset hh)

/-- The Lamperti transform is monotone because the path decreases and the
clock inverse increases. -/
theorem xiOf_mono (hF : IsLampertiPath F H) : Monotone (xiOf F) := by
  intro u v huv
  let hu : ℝ := sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  let hv : ℝ := sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (v : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have huv' : hu ≤ hv := inverse_clock_mono hF huv
  have hFmono : F hv ≤ F hu := hF.antitone huv'
  by_cases hzu : F hu = 0
  · have hzv : F hv = 0 := le_antisymm (by simpa [hzu] using hFmono) (hF.nonneg hv)
    simp [xiOf, hu, hv, hzu, hzv]
  · by_cases hzv : F hv = 0
    · simp [xiOf, hu, hv, hzu, hzv]
    · have hpu : 0 < F hu := lt_of_le_of_ne (hF.nonneg hu) (Ne.symm hzu)
      have hpv : 0 < F hv := lt_of_le_of_ne (hF.nonneg hv) (Ne.symm hzv)
      have hlog : Real.log (F hv) ≤ Real.log (F hu) :=
        Real.log_le_log hpv hFmono
      have hneglog : -Real.log (F hu) ≤ -Real.log (F hv) :=
        neg_le_neg hlog
      simpa [xiOf, hu, hv, hzu, hzv] using
        (EReal.coe_le_coe_iff.mpr hneglog)

/-- The right inverse at the clock value of an alive time is that time. -/
theorem inverse_clock_at_clock (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    sInf {x : ℝ | ∃ hx : 0 ≤ x,
      clockOf F ⟨h, hh⟩ < clockOf F ⟨x, hx⟩} = h := by
  let S : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    clockOf F ⟨h, hh⟩ < clockOf F ⟨x, hx⟩}
  have hnonempty : S.Nonempty := by
    let t : ℝ := (h + H) / 2
    have hlt : h < t := by dsimp [t]; linarith
    have htH : t < H := by dsimp [t]; linarith
    have ht0 : 0 ≤ t := le_trans hh hlt.le
    refine ⟨t, ?_⟩
    exact ⟨ht0, clockOf_strict_of_lt hF hh hlt htH⟩
  have hlower : ∀ x ∈ S, h ≤ x := by
    intro x hx
    by_contra hnot
    have hxh : x < h := lt_of_not_ge hnot
    have hle : clockOf F ⟨x, hx.choose⟩ ≤ clockOf F ⟨h, hh⟩ :=
      clockOf_mono F hxh.le
    exact (not_lt_of_ge hle) hx.choose_spec
  have hbelow : BddBelow S := ⟨h, hlower⟩
  change sInf S = h
  apply le_antisymm
  · by_contra hnot
    have hspos : h < sInf S := lt_of_not_ge hnot
    let y : ℝ := (h + sInf S) / 2
    have hy₁ : h < y := by dsimp [y]; linarith
    have hy₂ : y < sInf S := by dsimp [y]; linarith
    let k : ℝ := (h + min y H) / 2
    have hmin : h < min y H := lt_min hy₁ hH
    have hk₁ : h < k := by dsimp [k]; linarith
    have hk₂ : k < y := by
      dsimp [k]
      have hky : min y H ≤ y := min_le_left _ _
      linarith
    have hkH : k < H := by
      dsimp [k]
      have hkh : min y H ≤ H := min_le_right _ _
      linarith
    have hk0 : 0 ≤ k := le_trans hh hk₁.le
    have hmem : k ∈ S :=
      ⟨hk0, clockOf_strict_of_lt hF hh hk₁ hkH⟩
    have hle : sInf S ≤ k := csInf_le hbelow hmem
    exact (not_lt_of_ge hle) (lt_trans hk₂ hy₂)
  · exact le_csInf hnonempty hlower

/-- At the clock value of an alive time, the transform is the negative
logarithm of the path. -/
theorem xiOf_at_clock (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    xiOf F (clockOf F ⟨h, hh⟩).toNNReal =
      ((-Real.log (F h) : ℝ) : EReal) := by
  have hclock_ne_top : clockOf F ⟨h, hh⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh hH
  have hcast :
      ((clockOf F ⟨h, hh⟩).toNNReal : ℝ≥0∞) = clockOf F ⟨h, hh⟩ := by
    exact ENNReal.coe_toNNReal hclock_ne_top
  have hinv' : sInf {x : ℝ | ∃ hx : 0 ≤ x,
      clockOf F ⟨h, hh⟩ < clockOf F ⟨x, hx⟩} = h :=
    inverse_clock_at_clock hF hh hH
  unfold xiOf
  rw [hcast, hinv']
  rw [ite_eq_right (ne_of_gt (hF.pos_of_lt hh hH))]

/-- The logarithmic transform of the path inherits its right continuity
where the path is positive. -/
theorem negLog_path_continuousWithinAt (hF : IsLampertiPath F H) {h : ℝ}
    (hpos : 0 < F h) :
    ContinuousWithinAt (fun x : ℝ => -Real.log (F x)) (Set.Ici h) h := by
  have hlog : ContinuousAt (fun y : ℝ => -Real.log y) (F h) :=
    (Real.continuousAt_log (ne_of_gt hpos)).neg
  exact hlog.continuousWithinAt.comp (hF.rightCont h) (Set.mapsTo_univ _ _)

/-- Immediately to the right of a time with finite transform, the transform
takes a value below any prescribed larger extended-real level. -/
theorem exists_xiOf_between (hF : IsLampertiPath F H) (u : ℝ≥0)
    {y : EReal} (hy : xiOf F u < y) :
    ∃ v : ℝ≥0, u < v ∧ xiOf F v < y := by
  let hstar : ℝ := sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have hu_finite : xiOf F u ≠ ⊤ := ne_top_of_lt hy
  have hexists := (xiOf_ne_top_iff hF u).mp hu_finite
  obtain ⟨h0, hh0, h0H, huclock⟩ := hexists
  have hstar_nonneg : 0 ≤ hstar := inverse_clock_nonneg hF u
  have hstar_lt_h0 : hstar ≤ h0 := csInf_le
    ⟨0, fun _ hx => hx.choose⟩ ⟨hh0, huclock⟩
  have hstarH : hstar < H := lt_of_le_of_lt hstar_lt_h0 h0H
  have hstarFpos : 0 < F hstar := hF.pos_of_lt hstar_nonneg hstarH
  have hxi : xiOf F u = ((-Real.log (F hstar) : ℝ) : EReal) := by
    unfold xiOf
    rw [ite_eq_right (ne_of_gt hstarFpos)]
  have hz : ∃ z : ℝ, -Real.log (F hstar) < z ∧ (z : EReal) < y := by
    by_cases hyTop : y = ⊤
    · refine ⟨-Real.log (F hstar) + 1, by linarith, ?_⟩
      simpa [hyTop] using
        (EReal.coe_lt_top (-Real.log (F hstar) + 1))
    · have hyBot : y ≠ ⊥ := by
        intro heq
        rw [heq] at hy
        exact (not_lt_of_ge bot_le) hy
      have hycoe : (y.toReal : EReal) = y := EReal.coe_toReal hyTop hyBot
      have hyreal : -Real.log (F hstar) < y.toReal := by
        have h' : ((-Real.log (F hstar) : ℝ) : EReal) < (y.toReal : EReal) := by
          rw [hycoe]
          simpa [hxi] using hy
        exact EReal.coe_lt_coe_iff.mp h'
      let z : ℝ := (-Real.log (F hstar) + y.toReal) / 2
      have hz₁ : -Real.log (F hstar) < z := by
        dsimp [z]
        linarith
      have hz₂ : z < y.toReal := by
        dsimp [z]
        linarith
      refine ⟨z, hz₁, ?_⟩
      rw [← hycoe]
      exact EReal.coe_lt_coe_iff.mpr hz₂
  obtain ⟨z, hz₁, hz₂⟩ := hz
  have hlogcont := negLog_path_continuousWithinAt hF hstarFpos
  have hlogcont' : ContinuousWithinAt (fun x : ℝ => -Real.log (F x))
      (Set.Ioi hstar) hstar := hlogcont.mono Set.Ioi_subset_Ici_self
  have hlogEvent : ∀ᶠ r in 𝓝[>] hstar, -Real.log (F r) < z :=
    hlogcont'.eventually (IsOpen.mem_nhds isOpen_Iio hz₁)
  have hrightEvent : ∀ᶠ r in 𝓝[>] hstar, r ∈ Set.Ioi hstar :=
    self_mem_nhdsWithin
  have hleftEvent : ∀ᶠ r in 𝓝[>] hstar, r ∈ Set.Iio H :=
    mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Iio hstarH)
  obtain ⟨h', ⟨⟨hlog, hgreater⟩, hless⟩⟩ :=
    (hlogEvent.and hrightEvent).and hleftEvent |>.exists
  have hh' : 0 ≤ h' := le_trans hstar_nonneg hgreater.le
  have hbelow : BddBelow
      {x : ℝ | ∃ hx : 0 ≤ x, (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩} :=
    ⟨0, fun _ hx => hx.choose⟩
  have hnonempty : ({x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩} : Set ℝ).Nonempty :=
    inverse_clock_nonempty hF u
  have hmem : ∃ x ∈ {x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}, x < h' :=
    (csInf_lt_iff hbelow hnonempty).mp hgreater
  obtain ⟨x, hxmem, hxh'⟩ := hmem
  have hx0 := hxmem.choose
  have hclockle : clockOf F ⟨x, hx0⟩ ≤ clockOf F ⟨h', hh'⟩ :=
    clockOf_mono F hxh'.le
  have hcross : (u : ℝ≥0∞) < clockOf F ⟨h', hh'⟩ :=
    lt_of_lt_of_le hxmem.choose_spec hclockle
  have hclockfin : clockOf F ⟨h', hh'⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh' hless
  let T : ℝ≥0 := (clockOf F ⟨h', hh'⟩).toNNReal
  have hTcast : (T : ℝ≥0∞) = clockOf F ⟨h', hh'⟩ :=
    ENNReal.coe_toNNReal hclockfin
  have huT : u < T := by
    apply ENNReal.coe_lt_coe.mp
    simpa [hTcast] using hcross
  let v : ℝ≥0 := ⟨((u : ℝ) + T) / 2, by positivity⟩
  have huR : (u : ℝ) < T := by exact_mod_cast huT
  have huvR : (u : ℝ) < ((u : ℝ) + (T : ℝ)) / 2 := by
    linarith
  have huv : u < v := by
    apply NNReal.coe_lt_coe.mpr
    change (u : ℝ) < ((u : ℝ) + (T : ℝ)) / 2
    exact huvR
  have hvTR : ((u : ℝ) + (T : ℝ)) / 2 < T := by
    linarith
  have hvT : v < T := by
    apply NNReal.coe_lt_coe.mpr
    change ((u : ℝ) + (T : ℝ)) / 2 < (T : ℝ)
    exact hvTR
  have hvxi : xiOf F v ≤ xiOf F T := (xiOf_mono hF) hvT.le
  have hTxi := xiOf_at_clock hF hh' hless
  have hz' : xiOf F T < (z : EReal) := by
    rw [hTxi]
    exact EReal.coe_lt_coe_iff.mpr hlog
  exact ⟨v, huv, lt_of_le_of_lt hvxi (hz'.trans hz₂)⟩

/-- Right continuity of the Lamperti transform follows from monotonicity and
the right-continuity of the logarithmic path. -/
theorem xiOf_continuousWithinAt (hF : IsLampertiPath F H) (u : ℝ≥0) :
    ContinuousWithinAt (xiOf F) (Set.Ici u) u := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun y hy => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact hb.trans_le ((xiOf_mono hF) hv)
  · obtain ⟨v, huv, hvy⟩ := exists_xiOf_between hF u hy
    filter_upwards [Ico_mem_nhdsGE huv] with v' hv'
    exact (xiOf_mono hF hv'.2.le).trans_lt hvy

/-- Recover the path value from the Lamperti transform at its clock time. -/
theorem xiOf_reconstruct_path (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    F h = Real.exp (-(xiOf F (clockOf F ⟨h, hh⟩).toNNReal).toReal) := by
  have hpos : 0 < F h := hF.pos_of_lt hh hH
  rw [xiOf_at_clock hF hh hH]
  simp only [EReal.toReal_coe]
  rw [neg_neg, Real.exp_log hpos]

/-- At finite transformed times, the Lamperti density is the square root of
the path at the inverse clock location. -/
theorem xiOf_exp_eq_sqrt (hF : IsLampertiPath F H) (u : ℝ≥0)
    (hu : xiOf F u ≠ ⊤) :
    ENNReal.ofReal (Real.exp (-(xiOf F u).toReal / 2)) =
      ENNReal.ofReal (Real.sqrt (F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
        (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}))) := by
  let a : ℝ := sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  have ha0 : 0 ≤ a := by
    exact inverse_clock_nonneg hF u
  have hapos : 0 < F a := by
    have hane : F a ≠ 0 := by
      intro hz
      apply hu
      simp [xiOf, a, hz]
    exact lt_of_le_of_ne (hF.nonneg a) (Ne.symm hane)
  have hxi : xiOf F u = ((-Real.log (F a) : ℝ) : EReal) := by
    unfold xiOf
    simp only [a]
    rw [ite_eq_right (ne_of_gt hapos)]
  rw [hxi]
  change ENNReal.ofReal (Real.exp (-(((-Real.log (F a) : ℝ) : EReal).toReal) / 2)) =
    ENNReal.ofReal (Real.sqrt (F a))
  simp only [EReal.toReal_coe]
  congr 1
  have hlog : (-(-Real.log (F a))) / 2 = Real.log (F a) / 2 := by ring
  rw [hlog, ← Real.log_sqrt hapos.le, Real.exp_log (Real.sqrt_pos.2 hapos)]

/-- At the clock value of an alive point, the transformed density is the
square root of the path at that point. -/
theorem xiOf_exp_at_clock_eq_sqrt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    ENNReal.ofReal (Real.exp
      (-(xiOf F (clockOf F ⟨h, hh⟩).toNNReal).toReal / 2)) =
      ENNReal.ofReal (Real.sqrt (F h)) := by
  have hclockTop : clockOf F ⟨h, hh⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh hH
  have hxi : xiOf F (clockOf F ⟨h, hh⟩).toNNReal =
      ((-Real.log (F h) : ℝ) : EReal) := xiOf_at_clock hF hh hH
  have hfinite : xiOf F (clockOf F ⟨h, hh⟩).toNNReal ≠ ⊤ := by
    rw [hxi]
    exact EReal.coe_ne_top _
  have hpoint := xiOf_exp_eq_sqrt hF (clockOf F ⟨h, hh⟩).toNNReal hfinite
  have hinv : sInf {x : ℝ | ∃ hx : 0 ≤ x,
      ((clockOf F ⟨h, hh⟩).toNNReal : ℝ≥0∞) < clockOf F ⟨x, hx⟩} = h := by
    have hcast : ((clockOf F ⟨h, hh⟩).toNNReal : ℝ≥0∞) = clockOf F ⟨h, hh⟩ :=
      ENNReal.coe_toNNReal hclockTop
    rw [hcast]
    exact inverse_clock_at_clock hF hh hH
  rw [hpoint, hinv]

/-- An antitone Lamperti path approaches its left infimum from the left. -/
theorem IsLampertiPath.tendsto_left_inf (hF : IsLampertiPath F H) (h : ℝ) :
    Tendsto F (𝓝[<] h) (𝓝 (sInf (F '' Set.Iio h))) := by
  have hne : (Set.Iio h).Nonempty := ⟨h - 1, by simp⟩
  have hbdd : BddBelow (F '' Set.Iio h) := ⟨0, by
    rintro y ⟨x, hx, rfl⟩
    exact hF.nonneg x⟩
  have hLx (x : ℝ) (hx : x < h) : sInf (F '' Set.Iio h) ≤ F x :=
    csInf_le hbdd ⟨x, hx, rfl⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun y hy => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact lt_of_lt_of_le hb (hLx x hx)
  · obtain ⟨z, hz, hzy⟩ := (csInf_lt_iff hbdd (hne.image F)).mp hy
    obtain ⟨x, hx, rfl⟩ := hz
    filter_upwards [Ioo_mem_nhdsLT hx] with x' hx'
    exact lt_of_le_of_lt (hF.antitone hx'.1.le) hzy
/-- A clock threshold strictly below the clock at an alive point has its
inverse strictly before that point. -/
theorem inverse_clock_lt_of_lt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 < h) (hH : h < H) (u : ℝ≥0)
    (hu : (u : ℝ≥0∞) < clockOf F ⟨h, hh.le⟩) :
    sInf {x : ℝ | ∃ hx : 0 ≤ x, (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩} < h := by
  let C : ℝ → ℝ := fun x =>
    (clockOf F ⟨max x 0, le_max_right x 0⟩).toReal
  have hclockTop : clockOf F ⟨h, hh.le⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh.le hH
  have huReal : (u : ℝ) < C h := by
    have hu' : ENNReal.ofReal (u : ℝ) < clockOf F ⟨h, hh.le⟩ := by simpa using hu
    have hreal := (ENNReal.ofReal_lt_iff_lt_toReal u.val_nonneg hclockTop).mp hu'
    simpa [C, max_eq_left hh.le] using hreal
  have hIco : Set.Ico 0 H ∈ 𝓝 h :=
    Filter.mem_of_superset (Ioo_mem_nhds hh hH) fun x hx => ⟨hx.1.le, hx.2⟩
  have hcont : ContinuousAt C h := (clockOf_continuousOn_Ico hF).continuousAt hIco
  have hev : ∀ᶠ x in 𝓝[<] h, (u : ℝ) < C x :=
    mem_nhdsWithin_of_mem_nhds (hcont.eventually (Ioi_mem_nhds huReal))
  have hpos : ∀ᶠ x in 𝓝[<] h, 0 < x :=
    mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Ioi hh)
  have hlt : ∀ᶠ x in 𝓝[<] h, x < h := self_mem_nhdsWithin
  obtain ⟨x, ⟨hCx, hxpos⟩, hxh⟩ := (hev.and hpos).and hlt |>.exists
  have hxclockTop : clockOf F ⟨x, hxpos.le⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hxpos.le (lt_trans hxh hH)
  have hCx' : (u : ℝ) < (clockOf F ⟨x, hxpos.le⟩).toReal := by
    simpa [C, max_eq_left hxpos.le] using hCx
  have hCxENN : (u : ℝ≥0∞) < clockOf F ⟨x, hxpos.le⟩ :=
    (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hxclockTop).mp (by simpa using hCx')
  have hbelow : BddBelow {y : ℝ | ∃ hy : 0 ≤ y,
      (u : ℝ≥0∞) < clockOf F ⟨y, hy⟩} :=
    ⟨0, fun _ hy => hy.choose⟩
  have hnonempty : ({y : ℝ | ∃ hy : 0 ≤ y,
      (u : ℝ≥0∞) < clockOf F ⟨y, hy⟩} : Set ℝ).Nonempty :=
    inverse_clock_nonempty hF u
  exact (csInf_lt_iff hbelow hnonempty).2 ⟨x, ⟨hxpos.le, hCxENN⟩, hxh⟩

/-- As clock thresholds approach the clock at an alive point from below, their
right inverses approach that point from below. -/
theorem inverse_clock_tendsto_left (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 < h) (hH : h < H) :
    Tendsto (fun u : ℝ≥0 => sInf {x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩})
      (𝓝[<] (clockOf F ⟨h, hh.le⟩).toNNReal) (𝓝[<] h) := by
  let T : ℝ≥0 := (clockOf F ⟨h, hh.le⟩).toNNReal
  have hTtop : clockOf F ⟨h, hh.le⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh.le hH
  have hTcast : (T : ℝ≥0∞) = clockOf F ⟨h, hh.le⟩ :=
    ENNReal.coe_toNNReal hTtop
  have hinvLt : ∀ᶠ u : ℝ≥0 in 𝓝[<] T,
      sInf {x : ℝ | ∃ hx : 0 ≤ x,
        (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩} < h := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    apply inverse_clock_lt_of_lt hF hh hH u
    rw [← hTcast]
    exact_mod_cast hu
  have hInvLower {b : ℝ} (hb0 : 0 ≤ b) (hbH : b < h)
      (hbT : (clockOf F ⟨b, hb0⟩).toNNReal < T) :
      ∀ᶠ u : ℝ≥0 in 𝓝[<] T, b ≤ sInf {x : ℝ | ∃ hx : 0 ≤ x,
        (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩} := by
    have hbtop : clockOf F ⟨b, hb0⟩ ≠ ⊤ :=
      clockOf_ne_top_of_lt hF hb0 (lt_trans hbH hH)
    have hbcast : ((clockOf F ⟨b, hb0⟩).toNNReal : ℝ≥0∞) =
        clockOf F ⟨b, hb0⟩ := ENNReal.coe_toNNReal hbtop
    filter_upwards [Ioo_mem_nhdsLT (α := ℝ≥0) hbT] with u hu
    have huclock : clockOf F ⟨b, hb0⟩ < (u : ℝ≥0∞) := by
      rw [← hbcast]
      exact_mod_cast hu.1
    have hSnonempty := inverse_clock_nonempty hF u
    apply le_csInf hSnonempty
    intro x hx
    by_contra hxb
    have hxb' : x < b := lt_of_not_ge hxb
    have hmono : clockOf F ⟨x, hx.choose⟩ ≤ clockOf F ⟨b, hb0⟩ :=
      clockOf_mono F hxb'.le
    exact (not_lt_of_ge hmono) (huclock.trans hx.choose_spec)
  have hlim : Tendsto (fun u : ℝ≥0 => sInf {x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}) (𝓝[<] T) (𝓝 h) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · let b : ℝ := (max y 0 + h) / 2
      have hb0 : 0 ≤ b := by dsimp [b]; positivity
      have hyb : y < b := by
        dsimp [b]
        have hymax : y ≤ max y 0 := le_max_left _ _
        have hmaxH : max y 0 < h := max_lt hy hh
        linarith
      have hbh : b < h := by
        dsimp [b]
        have hmaxH : max y 0 < h := max_lt hy hh
        linarith
      have hclock : clockOf F ⟨b, hb0⟩ < clockOf F ⟨h, hh.le⟩ :=
        clockOf_strict_of_lt hF hb0 hbh hH
      have hbtop : clockOf F ⟨b, hb0⟩ ≠ ⊤ :=
        clockOf_ne_top_of_lt hF hb0 (lt_trans hbh hH)
      have hbT : (clockOf F ⟨b, hb0⟩).toNNReal < T := by
        by_contra hn
        have hle : T ≤ (clockOf F ⟨b, hb0⟩).toNNReal := le_of_not_gt hn
        have hle' : (T : ℝ≥0∞) ≤ (clockOf F ⟨b, hb0⟩).toNNReal :=
          ENNReal.coe_le_coe.mpr hle
        rw [hTcast, ENNReal.coe_toNNReal hbtop] at hle'
        exact (not_le_of_gt hclock) hle'
      filter_upwards [hInvLower hb0 hbh hbT] with u hu
      exact lt_of_lt_of_le hyb hu
    · filter_upwards [hinvLt] with u hu
      exact lt_trans hu hy
  have hwithin : ∀ᶠ u : ℝ≥0 in 𝓝[<] T,
      sInf {x : ℝ | ∃ hx : 0 ≤ x,
        (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩} ∈ Set.Iio h :=
    hinvLt.mono fun _ hu => hu
  exact tendsto_nhdsWithin_iff.mpr ⟨hlim, hwithin⟩

/-- Before the clock reaches an alive point, the transformed value is the
negative logarithm at its inverse-clock location. -/
theorem xiOf_toReal_eq_negLog_inverse (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 < h) (hH : h < H) (u : ℝ≥0)
    (hu : (u : ℝ≥0∞) < clockOf F ⟨h, hh.le⟩) :
    (xiOf F u).toReal = -Real.log (F (sInf {x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩})) := by
  let a : ℝ := sInf {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}
  have ha0 : 0 ≤ a := inverse_clock_nonneg hF u
  have haH : a < H := lt_trans (inverse_clock_lt_of_lt hF hh hH u hu) hH
  have hapos : 0 < F a := hF.pos_of_lt ha0 haH
  have hxi : xiOf F u = ((-Real.log (F a) : ℝ) : EReal) := by
    unfold xiOf
    simp only [a]
    rw [ite_eq_right (ne_of_gt hapos)]
  rw [hxi]
  simp only [EReal.toReal_coe]
  simp [a]

/-- The transformed path is nonnegative in extended-real coordinates. -/
theorem xiOf_nonneg (hF : IsLampertiPath F H) (u : ℝ≥0) : 0 ≤ xiOf F u := by
  have hmono := xiOf_mono hF (show (0 : ℝ≥0) ≤ u from u.val_nonneg)
  simpa [xiOf_zero hF] using hmono
/-- Monotonicity makes the Lamperti transform measurable for integration. -/
theorem xiOf_measurable (hF : IsLampertiPath F H) : Measurable (xiOf F) :=
  (xiOf_mono hF).measurable

/-- The nonnegative density in the Lamperti integral is measurable. -/
theorem measurable_exp_xiOf (hF : IsLampertiPath F H) :
    Measurable (fun u : ℝ≥0 =>
      if xiOf F u = ⊤ then (0 : ℝ≥0∞)
      else ENNReal.ofReal (Real.exp (-(xiOf F u).toReal / 2))) := by
  have hxi : Measurable (xiOf F) := xiOf_measurable hF
  have htop : MeasurableSet {u : ℝ≥0 | xiOf F u = ⊤} :=
    measurableSet_eq_fun hxi measurable_const
  have hreal : Measurable (fun u : ℝ≥0 => Real.exp (-(xiOf F u).toReal / 2)) := by
    have htoReal : Measurable (fun u : ℝ≥0 => (xiOf F u).toReal) :=
      measurable_ereal_toReal.comp hxi
    exact Real.measurable_exp.comp (htoReal.neg.div_const 2)
  exact Measurable.ite htop measurable_const
    (ENNReal.measurable_ofReal.comp hreal)

end LISPowerLaw.Proofs.Lamperti

end
