module

public import LISPowerLaw.Proofs.Lamperti.XiOfLamperti

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The real-valued embedding of the nonnegative reals has exactly the
nonnegative reals as its range. -/
theorem nnreal_toReal_range : Set.range NNReal.toReal = Set.Ici (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.val_nonneg
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The coercion from nonnegative reals is a measurable embedding. -/
theorem nnreal_toReal_measurableEmbedding : MeasurableEmbedding NNReal.toReal := by
  change MeasurableEmbedding (Nonneg.val : Nonneg ℝ → ℝ)
  apply Topology.IsEmbedding.measurableEmbedding Nonneg.isEmbedding_val
  change MeasurableSet (Set.range NNReal.toReal)
  rw [nnreal_toReal_range]
  exact measurableSet_Ici

/-- Mapping the campaign's nonnegative Lebesgue measure to the real line gives
real Lebesgue measure restricted to the nonnegative half-line. -/
theorem map_lebesgueNNRealM_toReal :
    Measure.map NNReal.toReal lebesgueNNRealM =
      volume.restrict (Set.Ici (0 : ℝ)) := by
  rw [show lebesgueNNRealM = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    nnreal_toReal_measurableEmbedding.map_comap, nnreal_toReal_range]

/-- The Lamperti density, with zero value after the transformed path becomes infinite. -/
noncomputable def xiOfDensity (F : ℝ → ℝ) (u : ℝ≥0) : ℝ≥0∞ :=
  if xiOf F u = ⊤ then 0
  else ENNReal.ofReal (Real.exp (-(xiOf F u).toReal / 2))

/-- On every clock interval before extinction, integrating the transformed
density recovers the original time. -/
theorem xiOfDensity_lintegral_clock_interval (hF : IsLampertiPath F H)
    {h : ℝ} (hh : 0 ≤ h) (hH : h < H) :
    ∫⁻ u in Set.Ioc (0 : ℝ≥0) (clockOf F ⟨h, hh⟩).toNNReal,
      xiOfDensity F u ∂lebesgueNNRealM = ENNReal.ofReal h := by
  let q : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp
    (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))
  let T : ℝ≥0 := (clockOf F ⟨h, hh⟩).toNNReal
  have hclockTop : clockOf F ⟨h, hh⟩ ≠ ⊤ := clockOf_ne_top_of_lt hF hh hH
  have hTcast : (T : ℝ≥0∞) = clockOf F ⟨h, hh⟩ := ENNReal.coe_toNNReal hclockTop
  have hTreal : (T : ℝ) = (clockOf F ⟨h, hh⟩).toReal := by
    have heq := congrArg ENNReal.toReal hTcast
    simpa [T] using heq
  have hqmeas : Measurable q := by
    dsimp [q]
    exact (ENNReal.measurable_ofReal.comp <|
      Real.measurable_exp.comp
        ((measurable_ereal_toReal.comp (xiOf_measurable hF)).neg.div_const 2)).comp
          measurable_real_toNNReal
  have hEmbed := nnreal_toReal_measurableEmbedding
  have hset : NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) =
      Set.Ioc (0 : ℝ≥0) T := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioc]
    simp [T]
  have hcomp : ∀ u ∈ Set.Ioc (0 : ℝ≥0) T,
      q (NNReal.toReal u) = xiOfDensity F u := by
    intro u hu
    have hfinite : xiOf F u ≠ ⊤ := by
      by_cases heq : (u : ℝ≥0∞) = clockOf F ⟨h, hh⟩
      · have heq' : u = T := ENNReal.coe_injective (heq.trans hTcast.symm)
        subst u
        dsimp [T]
        rw [xiOf_at_clock hF hh hH]
        exact EReal.coe_ne_top _
      · exact (xiOf_ne_top_iff hF u).2 ⟨h, hh, hH, by
          have huT : (u : ℝ≥0∞) ≤ (T : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hu.2
          rw [hTcast] at huT
          exact lt_of_le_of_ne huT heq⟩
    simp [q, xiOfDensity, hfinite]
  have hrealIntegral :
      ∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), q r ∂(volume.restrict (Set.Ici (0 : ℝ))) =
        ∫⁻ u in Set.Ioc (0 : ℝ≥0) T, xiOfDensity F u ∂lebesgueNNRealM := by
    rw [← map_lebesgueNNRealM_toReal]
    rw [setLIntegral_map measurableSet_Ioc hqmeas hEmbed.measurable]
    rw [hset]
    exact setLIntegral_congr_fun measurableSet_Ioc hcomp
  have hrealIntegral' :
      ∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), q r ∂volume =
        ∫⁻ u in Set.Ioc (0 : ℝ≥0) T, xiOfDensity F u ∂lebesgueNNRealM := by
    rw [← hrealIntegral]
    have hsub : Set.Ioc (0 : ℝ) (T : ℝ) ⊆ Set.Ici (0 : ℝ) := by
      intro r hr
      exact le_of_lt hr.1
    change ∫⁻ r, q r ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) =
      ∫⁻ r, q r ∂((volume.restrict (Set.Ici (0 : ℝ))).restrict
        (Set.Ioc (0 : ℝ) (T : ℝ)))
    rw [Measure.restrict_restrict_of_subset hsub]
  have harea := lamperti_area_at_clock_nonneg hF hh hH
  rw [← hTreal] at harea
  change ∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), q r ∂volume = _ at harea
  exact hrealIntegral'.symm.trans harea

/-- A countable increasing sequence of alive times approaching the lifetime. -/
noncomputable def areaClockPoint (H : ℝ) (n : ℕ) : ℝ :=
  max 0 (H - 1 / ((n : ℝ) + 1))

theorem areaClockPoint_nonneg (H : ℝ) (n : ℕ) : 0 ≤ areaClockPoint H n :=
  le_max_left _ _

theorem areaClockPoint_lt (hH : 0 < H) (n : ℕ) : areaClockPoint H n < H := by
  have hrecip : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hraw : H - 1 / ((n : ℝ) + 1) < H := by linarith
  dsimp [areaClockPoint]
  exact max_lt hH hraw

theorem areaClockPoint_mono (H : ℝ) : Monotone (areaClockPoint H) := by
  have hinv : Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    intro m n hmn
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  intro m n hmn
  dsimp [areaClockPoint]
  apply max_le_max le_rfl
  exact sub_le_sub_left (hinv hmn) _

theorem areaClockPoint_tendsto (hH : 0 < H) :
    Tendsto (areaClockPoint H) atTop (𝓝 H) := by
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    convert (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0)).comp hsucc using 1
    norm_cast
  have hraw : Tendsto (fun n : ℕ => H - 1 / ((n : ℝ) + 1)) atTop (𝓝 H) := by
    simpa using tendsto_const_nhds.sub hinv
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < H - 1 / ((n : ℝ) + 1) :=
    hraw.eventually (Ioi_mem_nhds hH)
  have heq : (fun n : ℕ => areaClockPoint H n) =ᶠ[atTop]
      (fun n => H - 1 / ((n : ℝ) + 1)) := by
    filter_upwards [hpos] with n hn
    change max 0 (H - 1 / ((n : ℝ) + 1)) = _
    exact max_eq_right hn.le
  exact hraw.congr' heq.symm

/-- The transformed density restricted to the interval reached at index `n`. -/
noncomputable def xiOfDensityOnClock (F : ℝ → ℝ) (H : ℝ) (n : ℕ)
    (u : ℝ≥0) : ℝ≥0∞ :=
  (Set.Ioc (0 : ℝ≥0)
    (clockOf F ⟨areaClockPoint H n, areaClockPoint_nonneg H n⟩).toNNReal).indicator
      (xiOfDensity F) u

theorem measurable_xiOfDensityOnClock (hF : IsLampertiPath F H) (n : ℕ) :
    Measurable (xiOfDensityOnClock F H n) := by
  apply (measurable_exp_xiOf hF).indicator
  exact measurableSet_Ioc

theorem monotone_xiOfDensityOnClock (hF : IsLampertiPath F H) :
    Monotone (xiOfDensityOnClock F H) := by
  intro n m hnm u
  have htime := areaClockPoint_mono H hnm
  have hclock := clockOf_mono F (show
      (⟨areaClockPoint H n, areaClockPoint_nonneg H n⟩ : Set.Ici (0 : ℝ)) ≤
      ⟨areaClockPoint H m, areaClockPoint_nonneg H m⟩ from htime)
  have hclockm : clockOf F ⟨areaClockPoint H m, areaClockPoint_nonneg H m⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF (areaClockPoint_nonneg H m) (areaClockPoint_lt hF.pos_H m)
  have hT : (clockOf F ⟨areaClockPoint H n, areaClockPoint_nonneg H n⟩).toNNReal ≤
      (clockOf F ⟨areaClockPoint H m, areaClockPoint_nonneg H m⟩).toNNReal :=
    ENNReal.toNNReal_mono hclockm hclock
  by_cases hu : u ∈ Set.Ioc (0 : ℝ≥0)
      (clockOf F ⟨areaClockPoint H n, areaClockPoint_nonneg H n⟩).toNNReal
  · have hum : u ∈ Set.Ioc (0 : ℝ≥0)
        (clockOf F ⟨areaClockPoint H m, areaClockPoint_nonneg H m⟩).toNNReal :=
      ⟨hu.1, le_trans hu.2 hT⟩
    simp [xiOfDensityOnClock, hu, hum]
  · simp [xiOfDensityOnClock, hu]

theorem xiOfDensityOnClock_lintegral (hF : IsLampertiPath F H)
    (hH : 0 < H) (n : ℕ) :
    ∫⁻ u, xiOfDensityOnClock F H n u ∂lebesgueNNRealM =
      ENNReal.ofReal (areaClockPoint H n) := by
  change ∫⁻ u, (Set.Ioc (0 : ℝ≥0)
      (clockOf F ⟨areaClockPoint H n, areaClockPoint_nonneg H n⟩).toNNReal).indicator
        (xiOfDensity F) u ∂lebesgueNNRealM = _
  rw [lintegral_indicator measurableSet_Ioc]
  exact xiOfDensity_lintegral_clock_interval hF
    (areaClockPoint_nonneg H n) (areaClockPoint_lt hH n)

theorem lebesgueNNRealM_singleton_zero :
    lebesgueNNRealM ({0} : Set ℝ≥0) = 0 := by
  have hEmbed := nnreal_toReal_measurableEmbedding
  have himage : NNReal.toReal ⁻¹' ({0} : Set ℝ) = ({0} : Set ℝ≥0) := by
    ext u
    simp
  rw [← himage, ← hEmbed.map_apply, map_lebesgueNNRealM_toReal]
  simp

/-- The increasing clock intervals recover the full transformed density
almost everywhere. -/
theorem xiOfDensity_eq_iSup_clock_ae (hF : IsLampertiPath F H) :
    xiOfDensity F =ᵐ[lebesgueNNRealM]
      fun u => ⨆ n, xiOfDensityOnClock F H n u := by
  apply ae_iff.mpr
  have hbad : {u : ℝ≥0 | xiOfDensity F u ≠ ⨆ n, xiOfDensityOnClock F H n u}
      ⊆ ({0} : Set ℝ≥0) := by
    intro u hu
    by_contra huzero
    have hup : 0 < u := (pos_iff_ne_zero).2 huzero
    have htop : xiOf F u = ⊤ := by
      by_contra hfinite
      have hex := (xiOf_ne_top_iff hF u).1 hfinite
      rcases hex with ⟨x, hx0, hxH, hux⟩
      have hxEv : ∀ᶠ n : ℕ in atTop, x < areaClockPoint H n :=
        (areaClockPoint_tendsto hF.pos_H).eventually (Ioi_mem_nhds hxH)
      obtain ⟨n, hxn⟩ := hxEv.exists
      have hn0 := areaClockPoint_nonneg H n
      have hnH := areaClockPoint_lt hF.pos_H n
      have hclocklt := clockOf_strict_of_lt hF hx0 hxn hnH
      have hclocknTop := clockOf_ne_top_of_lt hF hn0 hnH
      have huclock : (u : ℝ≥0∞) <
          clockOf F ⟨areaClockPoint H n, hn0⟩ := lt_trans hux hclocklt
      have huEnd : u <
          (clockOf F ⟨areaClockPoint H n, hn0⟩).toNNReal := by
        apply ENNReal.coe_lt_coe.mp
        rw [ENNReal.coe_toNNReal hclocknTop]
        exact huclock
      have huMember : u ∈ Set.Ioc (0 : ℝ≥0)
          (clockOf F ⟨areaClockPoint H n, hn0⟩).toNNReal := ⟨hup, huEnd.le⟩
      have hval : xiOfDensityOnClock F H n u = xiOfDensity F u := by
        simp [xiOfDensityOnClock, huMember]
      have hle : xiOfDensityOnClock F H n u ≤ ⨆ m,
          xiOfDensityOnClock F H m u := le_iSup (fun m => xiOfDensityOnClock F H m u) n
      have hge : xiOfDensity F u ≤ ⨆ m,
          xiOfDensityOnClock F H m u := hval.symm.le.trans hle
      have hsup_le : (⨆ m, xiOfDensityOnClock F H m u) ≤ xiOfDensity F u := by
        apply iSup_le
        intro m
        by_cases hm : u ∈ Set.Ioc (0 : ℝ≥0)
            (clockOf F ⟨areaClockPoint H m, areaClockPoint_nonneg H m⟩).toNNReal
        · simp [xiOfDensityOnClock, hm]
        · simp [xiOfDensityOnClock, hm]
      exact hu (le_antisymm hge hsup_le)
    have hsup : (⨆ n, xiOfDensityOnClock F H n u) = 0 := by
      rw [ENNReal.iSup_eq_zero]
      intro n
      simp [xiOfDensityOnClock, xiOfDensity, htop]
    exact hu (by simp [xiOfDensity, htop, hsup])
  have hzero := lebesgueNNRealM_singleton_zero
  exact measure_mono_null hbad hzero

theorem xiOfDensity_lintegral_univ (hF : IsLampertiPath F H) :
    ∫⁻ u, xiOfDensity F u ∂lebesgueNNRealM = ENNReal.ofReal H := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (areaClockPoint H n))
      atTop (𝓝 (ENNReal.ofReal H)) :=
    ENNReal.tendsto_ofReal (areaClockPoint_tendsto hF.pos_H)
  have hHle : ENNReal.ofReal H ≤ ⨆ n, ENNReal.ofReal (areaClockPoint H n) :=
    le_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
      le_iSup (fun m => ENNReal.ofReal (areaClockPoint H m)) n)
  have hsup_le : (⨆ n, ENNReal.ofReal (areaClockPoint H n)) ≤ ENNReal.ofReal H := by
    apply iSup_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    exact le_of_lt (areaClockPoint_lt hF.pos_H n)
  calc
    ∫⁻ u, xiOfDensity F u ∂lebesgueNNRealM =
        ∫⁻ u, (⨆ n, xiOfDensityOnClock F H n u) ∂lebesgueNNRealM :=
      lintegral_congr_ae (xiOfDensity_eq_iSup_clock_ae hF)
    _ = ⨆ n, ∫⁻ u, xiOfDensityOnClock F H n u ∂lebesgueNNRealM :=
      MeasureTheory.lintegral_iSup (fun n => measurable_xiOfDensityOnClock hF n)
        (monotone_xiOfDensityOnClock hF)
    _ = ⨆ n, ENNReal.ofReal (areaClockPoint H n) :=
      iSup_congr fun n => xiOfDensityOnClock_lintegral hF hF.pos_H n
    _ = ENNReal.ofReal H := le_antisymm hsup_le hHle

end LISPowerLaw.Proofs.Lamperti

end
