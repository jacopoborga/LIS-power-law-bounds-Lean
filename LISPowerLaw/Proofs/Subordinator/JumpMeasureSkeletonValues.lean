module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureSkeleton
public import LISPowerLaw.Proofs.Subordinator.LeftLimitMeasurability

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The pre-passage endpoint reconstructed from rational values is the path's left limit. -/
theorem rationalPassageLeftValue_toReal_eq_leftLim (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0) (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞)) :
    (rationalPassageLeftValue (fun q => x q) a).toReal = Function.leftLim x t := by
  unfold rationalPassageLeftValue
  rw [hpassage]
  rw [ENNReal.toReal_iSup]
  · rw [monotone_leftLim_eq_rat_iSup x hx h0 t ht]
    congr 1
    funext q
    have hcond : ((q : ℝ≥0∞) < (t : ℝ≥0∞)) ↔ (q : ℝ≥0) < t := by
      change ((↑(q : ℝ≥0) : ℝ≥0∞) < (t : ℝ≥0∞)) ↔ (q : ℝ≥0) < t
      exact ENNReal.coe_lt_coe
    have hqnonneg : 0 ≤ x q := by
      rw [← h0]
      exact hx (show (0 : ℝ≥0) ≤ q by positivity)
    by_cases hq : (q : ℝ≥0) < t
    · simp [hcond, hq, hqnonneg]
    · simp [hcond, hq]
  · intro q
    split_ifs <;> simp

/-- The post-passage endpoint dominates the path value at a finite passage time. -/
theorem rationalPassageRightValue_ge_atPassageTime (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0) (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞)) :
    ENNReal.ofReal (x t) ≤ rationalPassageRightValue (fun q => x q) a := by
  have hxt_nonneg : 0 ≤ x t := by
    rw [← h0]
    exact hx (show (0 : ℝ≥0) ≤ t by positivity)
  unfold rationalPassageRightValue
  rw [hpassage]
  apply le_iInf
  intro q
  by_cases hq : t < (q : ℝ≥0)
  · have hcond : (t : ℝ≥0∞) < (q : ℝ≥0∞) := by
      exact ENNReal.coe_lt_coe.mpr hq
    simp [hcond]
    exact ENNReal.ofReal_le_ofReal (hx hq.le)
  · have hcond : ¬ (t : ℝ≥0∞) < (q : ℝ≥0∞) := by
      exact mt ENNReal.coe_lt_coe.mp hq
    simp [hcond]

/-- Right continuity identifies the reconstructed post-passage endpoint with the path value. -/
theorem rationalPassageRightValue_toReal_eq_atCrossingJump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞)) :
    (rationalPassageRightValue (fun q => x q) a).toReal = x t := by
  let R := rationalPassageRightValue (fun q => x q) a
  have htime := hpassage
  have hxt_nonneg : 0 ≤ x t := by
    rw [← h0]
    exact hx (show (0 : ℝ≥0) ≤ t by positivity)
  have hR_le (q : ℚ≥0) (hq : t < (q : ℝ≥0)) : R ≤ ENNReal.ofReal (x q) := by
    dsimp [R, rationalPassageRightValue]
    rw [htime]
    have hcond : (t : ℝ≥0∞) < (q : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hq
    calc
      _ ≤ (if (t : ℝ≥0∞) < (q : ℝ≥0∞) then
            ENNReal.ofReal (max 0 (x q)) else ∞) := iInf_le _ q
      _ = ENNReal.ofReal (x q) := by
        have hqnonneg : 0 ≤ x q := by
          rw [← h0]
          exact hx (show (0 : ℝ≥0) ≤ q by positivity)
        simp [hcond, hqnonneg]
  obtain ⟨r, htr, _hr⟩ := exists_rat_btwn
    (show (t : ℝ) < (t : ℝ) + 1 by linarith)
  have hr_nonneg : 0 ≤ r := by
    exact_mod_cast (NNReal.coe_nonneg t).trans_lt htr |>.le
  let q₀ : ℚ≥0 := ⟨r, hr_nonneg⟩
  have htq₀ : t < (q₀ : ℝ≥0) := by exact_mod_cast htr
  have hRfinite : R ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hR_le q₀ htq₀)
  have hRlower (s : ℝ≥0) (hst : t < s) : R.toReal ≤ x s := by
    obtain ⟨r, htr, hrs⟩ := exists_rat_btwn (show (t : ℝ) < (s : ℝ) by exact_mod_cast hst)
    have hr_nonneg : 0 ≤ r := by
      exact_mod_cast (NNReal.coe_nonneg t).trans_lt htr |>.le
    let q : ℚ≥0 := ⟨r, hr_nonneg⟩
    have htq : t < (q : ℝ≥0) := by exact_mod_cast htr
    have hqs : (q : ℝ≥0) < s := by exact_mod_cast hrs
    have hqsval : x q ≤ x s := hx hqs.le
    have hxsn : 0 ≤ x s := by
      rw [← h0]
      exact hx (show (0 : ℝ≥0) ≤ s by positivity)
    have hle : R ≤ ENNReal.ofReal (x s) :=
      (hR_le q htq).trans (ENNReal.ofReal_le_ofReal hqsval)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa [ENNReal.toReal_ofReal hxsn] using hreal
  have hR_le_sInf : R.toReal ≤ sInf (x '' Set.Ioi t) := by
    have hnonempty : (x '' Set.Ioi t).Nonempty := by
      refine ⟨x (t + 1), ?_⟩
      exact ⟨t + 1, by simp, rfl⟩
    apply le_csInf hnonempty
    rintro y ⟨s, hs, rfl⟩
    exact hRlower s hs
  have hIoi : ContinuousWithinAt x (Set.Ioi t) t :=
    (hcont t).mono Set.Ioi_subset_Ici_self
  have hright : Function.rightLim x t = x t :=
    hx.continuousWithinAt_Ioi_iff_rightLim_eq.1 hIoi
  have hsInf : Function.rightLim x t = sInf (x '' Set.Ioi t) := hx.rightLim_eq_sInf
  have hsInf_eq : sInf (x '' Set.Ioi t) = x t := hsInf.symm.trans hright
  rw [hsInf_eq] at hR_le_sInf
  have hRupper : R ≤ ENNReal.ofReal (x t) :=
    (ENNReal.le_ofReal_iff_toReal_le hRfinite hxt_nonneg).2 hR_le_sInf
  have hRlower := rationalPassageRightValue_ge_atPassageTime x hx h0 t ht a hpassage
  have hrealUpper := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRupper
  have hrealLower := ENNReal.toReal_mono hRfinite hRlower
  simpa [ENNReal.toReal_ofReal hxt_nonneg] using le_antisymm hrealUpper hrealLower

/-- The two skeleton-reconstructed endpoints recover the size of the path jump. -/
theorem rationalPassageValues_recoverJump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (ha_left : Function.leftLim x t < a) (ha_right : a < x t) :
    (rationalPassageRightValue (fun q => x q) a).toReal -
      (rationalPassageLeftValue (fun q => x q) a).toReal =
        x t - Function.leftLim x t := by
  have hpassage := rationalPassageTime_eq_of_crossing_jump x hx t ht a ha_left ha_right
  rw [rationalPassageRightValue_toReal_eq_atCrossingJump x hx h0 hcont t ht a hpassage,
    rationalPassageLeftValue_toReal_eq_leftLim x hx h0 t ht a hpassage]

/-- At a level inside a jump, the measurable skeleton statistic returns its time and size. -/
theorem rationalLevelJumpData_eq_of_crossing_jump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (ha_left : Function.leftLim x t < a) (ha_right : a < x t) :
    rationalLevelJumpData (fun q => x q) a =
      (t, ⟨x t - Function.leftLim x t, sub_pos.mpr (lt_trans ha_left ha_right)⟩) := by
  have htime := rationalPassageTime_eq_of_crossing_jump x hx t ht a ha_left ha_right
  have hleft := rationalPassageLeftValue_toReal_eq_leftLim x hx h0 t ht a htime
  have hright := rationalPassageRightValue_toReal_eq_atCrossingJump
    x hx h0 hcont t ht a htime
  have hsize : 0 < x t - Function.leftLim x t := sub_pos.mpr (lt_trans ha_left ha_right)
  apply Prod.ext
  · simp [rationalLevelJumpData, htime]
  · apply Subtype.ext
    simp [rationalLevelJumpData, hleft, hright, hsize]

/-- Integrating over the vertical interval of one jump gives its jump-size weight. -/
theorem lintegral_rationalLevelJumpData_on_jump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a0 : ℝ)
    (ha_left : Function.leftLim x t < a0) (ha_right : a0 < x t)
    (g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞) :
    ∫⁻ a in Set.Ioo (Function.leftLim x t) (x t),
        g (rationalLevelJumpData (fun q => x q) a) ∂volume =
      ENNReal.ofReal (x t - Function.leftLim x t) *
        g (t, ⟨x t - Function.leftLim x t, sub_pos.mpr (lt_trans ha_left ha_right)⟩) := by
  have hconst : (fun a : ℝ => g (rationalLevelJumpData (fun q => x q) a)) =ᵐ[
      volume.restrict (Set.Ioo (Function.leftLim x t) (x t))]
      fun _ => g (t, ⟨x t - Function.leftLim x t,
        sub_pos.mpr (lt_trans ha_left ha_right)⟩) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact congrArg g (rationalLevelJumpData_eq_of_crossing_jump
      x hx h0 hcont t ht a ha.1 ha.2)
  rw [lintegral_congr_ae hconst, lintegral_const]
  have hmeasure : (volume.restrict (Set.Ioo (Function.leftLim x t) (x t))) Set.univ =
      volume (Set.Ioo (Function.leftLim x t) (x t)) := Measure.restrict_apply_univ _
  rw [hmeasure, Real.volume_Ioo]
  exact mul_comm _ _

/-- At any finite passage time which is a jump, the skeleton statistic returns that jump. -/
theorem rationalLevelJumpData_eq_of_passageTime_atJump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞))
    (hjump : Function.leftLim x t < x t) :
    rationalLevelJumpData (fun q => x q) a =
      (t, ⟨x t - Function.leftLim x t, sub_pos.mpr hjump⟩) := by
  have hleft := rationalPassageLeftValue_toReal_eq_leftLim x hx h0 t ht a hpassage
  have hright := rationalPassageRightValue_toReal_eq_atCrossingJump
    x hx h0 hcont t ht a hpassage
  have hsize : 0 < x t - Function.leftLim x t := sub_pos.mpr hjump
  apply Prod.ext
  · simp [rationalLevelJumpData, hpassage]
  · apply Subtype.ext
    simp [rationalLevelJumpData, hleft, hright, hsize]

/-- Positive reconstructed size at a finite positive passage time forces a genuine path jump. -/
theorem rationalLevelJumpData_eq_of_positive_passage (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞))
    (hsize : 0 < (rationalPassageRightValue (fun q => x q) a).toReal -
      (rationalPassageLeftValue (fun q => x q) a).toReal) :
    ∃ hJump : Function.leftLim x t < x t,
      rationalLevelJumpData (fun q => x q) a =
        (t, ⟨x t - Function.leftLim x t, sub_pos.mpr hJump⟩) := by
  have hleft := rationalPassageLeftValue_toReal_eq_leftLim x hx h0 t ht a hpassage
  have hright := rationalPassageRightValue_toReal_eq_atCrossingJump
    x hx h0 hcont t ht a hpassage
  have hsizeJump : Function.leftLim x t < x t := by
    rw [hright, hleft] at hsize
    linarith
  exact ⟨hsizeJump, rationalLevelJumpData_eq_of_passageTime_atJump
    x hx h0 hcont t ht a hpassage hsizeJump⟩

/-- Every positive-size candidate at a positive level comes from an actual path jump. -/
theorem rationalLevelJumpData_positive_is_pathJump (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (a : ℝ) (ha : 0 < a)
    (hsize : 0 < (rationalPassageRightValue (fun q => x q) a).toReal -
      (rationalPassageLeftValue (fun q => x q) a).toReal) :
    ∃ t : ℝ≥0, 0 < t ∧
      rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞) ∧
      ∃ hJump : Function.leftLim x t < x t,
      rationalLevelJumpData (fun q => x q) a =
        (t, ⟨x t - Function.leftLim x t, sub_pos.mpr hJump⟩) := by
  let τ := rationalPassageTime (fun q => x q) a
  have hfinite : τ ≠ ∞ := by
    intro htop
    have hright : rationalPassageRightValue (fun q => x q) a = ∞ := by
      unfold rationalPassageRightValue
      simp only [show rationalPassageTime (fun q => x q) a = τ from rfl, htop]
      simp
    have hleft_nonneg : 0 ≤ (rationalPassageLeftValue (fun q => x q) a).toReal :=
      ENNReal.toReal_nonneg
    rw [hright] at hsize
    simp only [ENNReal.toReal_top] at hsize
    linarith
  let t := τ.toNNReal
  have hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞) := by
    dsimp [t, τ]
    exact (ENNReal.coe_toNNReal hfinite).symm
  have ht : 0 < t := by
    dsimp [t, τ]
    have hpos := rationalPassageTime_pos_of_level_pos x h0 (hcont 0) a ha
    rw [hpassage] at hpos
    simpa using hpos
  obtain ⟨hjump, hdata⟩ := rationalLevelJumpData_eq_of_positive_passage
    x hx h0 hcont t ht a hpassage hsize
  exact ⟨t, ht, hpassage, hjump, hdata⟩

set_option linter.style.haveILetI false in
/-- A finite passage level lies between the path's left limit and its value. -/
theorem rationalPassageLevel_mem_jumpRange (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (_h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (t : ℝ≥0) (ht : 0 < t) (a : ℝ)
    (hpassage : rationalPassageTime (fun q => x q) a = (t : ℝ≥0∞)) :
    Function.leftLim x t ≤ a ∧ a ≤ x t := by
  constructor
  · by_contra hnot
    have ha : a < Function.leftLim x t := lt_of_not_ge hnot
    letI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hleft : Function.leftLim x t = sSup (x '' Set.Iio t) := hx.leftLim_eq_sSup
    have hbdd : BddAbove (x '' Set.Iio t) := by
      refine ⟨x t, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      exact hx hu.le
    have hnonempty : (x '' Set.Iio t).Nonempty := by
      refine ⟨x 0, ?_⟩
      exact ⟨0, ht, rfl⟩
    have hltSup : a < sSup (x '' Set.Iio t) := by rwa [← hleft]
    obtain ⟨y, ⟨u, hu, rfl⟩, hau⟩ := exists_lt_of_lt_csSup hnonempty hltSup
    obtain ⟨r, hur, hrt⟩ := exists_rat_btwn
      (show (u : ℝ) < (t : ℝ) by exact_mod_cast hu)
    have hr_nonneg : 0 ≤ r := by
      exact_mod_cast (NNReal.coe_nonneg u).trans_lt hur |>.le
    let q : ℚ≥0 := ⟨r, hr_nonneg⟩
    have huq : u ≤ (q : ℝ≥0) := by exact_mod_cast hur.le
    have hqt : (q : ℝ≥0) < t := by exact_mod_cast hrt
    have hcross : a < x q := hau.trans_le (hx huq)
    have hτq : rationalPassageTime (fun q => x q) a ≤ (q : ℝ≥0∞) := by
      unfold rationalPassageTime
      calc
        _ ≤ (if a < x q then (q : ℝ≥0∞) else ∞) := iInf_le _ q
        _ = (q : ℝ≥0∞) := by simp [hcross]
    have hqt' : (q : ℝ≥0∞) < (t : ℝ≥0∞) := by exact_mod_cast hqt
    rw [hpassage] at hτq
    exact (not_lt_of_ge hτq) hqt'
  · by_contra hnot
    have hta : x t < a := lt_of_not_ge hnot
    have hIoi : ContinuousWithinAt x (Set.Ioi t) t :=
      (hcont t).mono Set.Ioi_subset_Ici_self
    have hnear : ∀ᶠ s in 𝓝[Set.Ioi t] t, x s < a :=
      hIoi.eventually (Iio_mem_nhds hta)
    letI : NeBot (𝓝[Set.Ioi t] t) := nhdsWithin_Ioi_neBot le_rfl
    have hmem : ∀ᶠ s in 𝓝[Set.Ioi t] t, t < s := eventually_mem_nhdsWithin
    obtain ⟨s, hsa, hts⟩ := (hnear.and hmem).exists
    obtain ⟨r, htr, hrs⟩ := exists_rat_btwn
      (show (t : ℝ) < (s : ℝ) by exact_mod_cast hts)
    have hr_nonneg : 0 ≤ r := by
      exact_mod_cast (NNReal.coe_nonneg t).trans_lt htr |>.le
    let q : ℚ≥0 := ⟨r, hr_nonneg⟩
    have htq : t < (q : ℝ≥0) := by exact_mod_cast htr
    have hqs : (q : ℝ≥0) < s := by exact_mod_cast hrs
    have hqbelow : x q < a := (hx hqs.le).trans_lt hsa
    have hqleτ : (q : ℝ≥0∞) ≤ rationalPassageTime (fun q => x q) a := by
      unfold rationalPassageTime
      apply le_iInf
      intro r
      by_cases hcross : a < x r
      · have hrq : q ≤ r := by
          by_contra hnotqr
          have hrq' : r < q := lt_of_not_ge hnotqr
          have hrqNN : (r : ℝ≥0) < q := by exact_mod_cast hrq'
          exact (not_lt_of_ge (le_of_lt hqbelow)) (hcross.trans_le (hx hrqNN.le))
        have hrqNN : (q : ℝ≥0) ≤ r := by exact_mod_cast hrq
        have hcast : (q : ℝ≥0∞) ≤ (r : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hrqNN
        simpa [hcross] using hcast
      · simp [hcross]
    have htq' : (t : ℝ≥0∞) < (q : ℝ≥0∞) := by exact_mod_cast htq
    rw [hpassage] at hqleτ
    exact (not_le_of_gt htq') hqleτ

end LISPowerLaw.Proofs.Subordinator

end
