module

public import Mathlib
public import LISPowerLaw.Frozen.D81_subExcursion
public import LISPowerLaw.Frozen.D98_cellSignRelation
public import LISPowerLaw.Proofs.StrongBranching.CellRationalLimit
public import LISPowerLaw.Proofs.TagBranching.CellIntervals
public import LISPowerLaw.Proofs.Regularity.Core
public import LISPowerLaw.Proofs.Setup.W3Perm.Conc1

/-! Uniform continuity of the rescaled child path in its cell endpoints and height. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- The parent location corresponding to a convergent child minimizer converges with the cell
endpoints. -/
theorem tendsto_cellAffinePoint
    (aSeq cSeq uSeq : ℕ → I) (a c u : I)
    (ha : Tendsto aSeq atTop (𝓝 a)) (hc : Tendsto cSeq atTop (𝓝 c))
    (hu : Tendsto uSeq atTop (𝓝 u)) :
    Tendsto (fun n : ℕ =>
      (1 - (uSeq n : ℝ)) * (aSeq n : ℝ) + (uSeq n : ℝ) * (cSeq n : ℝ)) atTop
      (𝓝 ((1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ))) := by
  let affine : I × I × I → ℝ := fun z =>
    (1 - (z.1 : ℝ)) * (z.2.1 : ℝ) + (z.1 : ℝ) * (z.2.2 : ℝ)
  have hcont : Continuous affine := by fun_prop
  have htriple : Tendsto (fun n => (uSeq n, aSeq n, cSeq n)) atTop (𝓝 (u, a, c)) := by
    simpa only [nhds_prod_eq] using hu.prodMk (ha.prodMk hc)
  simpa [affine, Function.comp_def] using hcont.continuousAt.tendsto.comp htriple
/-- When the endpoints of a compact interval move continuously, a strict minimizer in its
interior remains the unique minimizer on all sufficiently close intervals. -/
theorem eventually_isUniqueMinOn_movingInterval
    (f : C(I, ℝ)) (a b m : I) (aSeq bSeq : ℕ → I)
    (ha : Tendsto aSeq atTop (𝓝 a)) (hb : Tendsto bSeq atTop (𝓝 b))
    (hmin : IsUniqueMinOn f a b m) :
    ∀ᶠ n : ℕ in atTop, IsUniqueMinOn f (aSeq n) (bSeq n) m := by
  have hfa : f m < f a := hmin.2.2 a le_rfl
    (le_of_lt (hmin.1.trans hmin.2.1)) (ne_of_lt hmin.1)
  have hfb : f m < f b := hmin.2.2 b
    (le_of_lt (hmin.1.trans hmin.2.1)) le_rfl (ne_of_gt hmin.2.1)
  have hleftNhds : {v : I | f m < f v} ∈ 𝓝 a :=
    f.continuous.continuousAt.eventually (Ioi_mem_nhds hfa)
  have hrightNhds : {v : I | f m < f v} ∈ 𝓝 b :=
    f.continuous.continuousAt.eventually (Ioi_mem_nhds hfb)
  obtain ⟨δa, hδa, hδaSub⟩ := Metric.mem_nhds_iff.mp hleftNhds
  obtain ⟨δb, hδb, hδbSub⟩ := Metric.mem_nhds_iff.mp hrightNhds
  have haClose : ∀ᶠ n : ℕ in atTop, dist (aSeq n) a < δa :=
    ha.eventually (Metric.ball_mem_nhds a hδa)
  have hbClose : ∀ᶠ n : ℕ in atTop, dist (bSeq n) b < δb :=
    hb.eventually (Metric.ball_mem_nhds b hδb)
  have hleft : ∀ᶠ n : ℕ in atTop, aSeq n < m :=
    ha.eventually (Iio_mem_nhds hmin.1)
  have hright : ∀ᶠ n : ℕ in atTop, m < bSeq n :=
    hb.eventually (Ioi_mem_nhds hmin.2.1)
  filter_upwards [haClose, hbClose, hleft, hright] with n hca hcb hnm hmn
  refine ⟨hnm, hmn, fun v hva hvb hvne => ?_⟩
  by_cases hav : a ≤ v
  · by_cases hvbFixed : v ≤ b
    · exact hmin.2.2 v hav hvbFixed hvne
    · have hvgt : b < v := lt_of_not_ge hvbFixed
      have hvclose : dist v b < δb := by
        change dist (v : ℝ) (b : ℝ) < δb
        rw [Real.dist_eq, abs_lt]
        have hcbR : |(bSeq n : ℝ) - (b : ℝ)| < δb := by
          change dist (bSeq n : ℝ) (b : ℝ) < δb at hcb
          simpa only [Real.dist_eq] using hcb
        have hcbBounds := abs_lt.mp hcbR
        have hvgtR : (b : ℝ) < (v : ℝ) := by exact_mod_cast hvgt
        have hvbR : (v : ℝ) ≤ (bSeq n : ℝ) := by exact_mod_cast hvb
        constructor
        · linarith [hδb, hvgtR]
        · linarith [hcbBounds.2, hvbR]
      exact hδbSub (Metric.mem_ball.mpr hvclose)
  · have hva' : aSeq n ≤ v := hva
    have hvclose : dist v a < δa := by
      change dist (v : ℝ) (a : ℝ) < δa
      rw [Real.dist_eq, abs_lt]
      have hcaR : |(aSeq n : ℝ) - (a : ℝ)| < δa := by
        change dist (aSeq n : ℝ) (a : ℝ) < δa at hca
        simpa only [Real.dist_eq] using hca
      have hcaBounds := abs_lt.mp hcaR
      have hvaR : (aSeq n : ℝ) ≤ (v : ℝ) := by exact_mod_cast hva
      have havR : ¬ (a : ℝ) ≤ (v : ℝ) := by exact_mod_cast hav
      constructor
      · linarith [hcaBounds.1, hvaR]
      · linarith [havR]
    exact hδaSub (Metric.mem_ball.mpr hvclose)

/-- The affine coordinate map from the unit child interval into its parent cell. -/
noncomputable def affineCellPoint (a c u : I) : I :=
  Set.projIcc 0 1 zero_le_one
    ((1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ))

def clampUnit (x : ℝ) : I :=
  ⟨max 0 (min 1 x), by
    constructor
    · exact le_max_left _ _
    · exact max_le_iff.mpr ⟨zero_le_one, min_le_left 1 x⟩⟩

theorem clampUnit_eq_left_cases (x : ℝ) (hx : x < 1) :
    (clampUnit x : ℝ) = if x ≤ 0 then 0 else x := by
  by_cases hx0 : x ≤ 0
  · simp [clampUnit, hx0, min_eq_right (le_trans hx0 zero_le_one)]
  · have hx0' : 0 < x := lt_of_not_ge hx0
    simp [clampUnit, hx0, min_eq_right hx.le, max_eq_right hx0'.le]

theorem clampUnit_eq_right_cases (x : ℝ) (hx : 0 < x) :
    (clampUnit x : ℝ) = if 1 ≤ x then 1 else x := by
  by_cases hx1 : 1 ≤ x
  · simp [clampUnit, hx1]
  · have hx1' : x < 1 := lt_of_not_ge hx1
    simp [clampUnit, hx1, min_eq_right hx1'.le, max_eq_right hx.le]
/-- Clipping rational interval endpoints to the child domain preserves an interior unique
minimum and its comparison set. -/
theorem isUniqueMinOn_clippedInterval_iff
    (f : I → ℝ) (l r : ℝ) (u : I)
    (hu : u ∈ Set.Ioo (0 : I) 1) (hl : l < 1) (hr : 0 < r) :
    IsUniqueMinOn f l r u ↔
      IsUniqueMinOn f (clampUnit l) (clampUnit r) u := by
  have hleftStrict : l < (u : ℝ) ↔ (clampUnit l : ℝ) < (u : ℝ) := by
    by_cases hl0 : l ≤ 0
    · rw [clampUnit_eq_left_cases l hl]
      rw [ite_eq_left hl0]
      exact ⟨fun _ => hu.1, fun _ => lt_of_le_of_lt hl0 hu.1⟩
    · rw [clampUnit_eq_left_cases l hl]
      simp [hl0]
  have hrightStrict : (u : ℝ) < r ↔ (u : ℝ) < (clampUnit r : ℝ) := by
    by_cases hr1 : 1 ≤ r
    · rw [clampUnit_eq_right_cases r hr]
      rw [ite_eq_left hr1]
      exact ⟨fun _ => hu.2, fun _ => lt_of_lt_of_le hu.2 hr1⟩
    · rw [clampUnit_eq_right_cases r hr]
      simp [hr1]
  have hleftLe (v : I) : l ≤ (v : ℝ) ↔ (clampUnit l : ℝ) ≤ (v : ℝ) := by
    by_cases hl0 : l ≤ 0
    · rw [clampUnit_eq_left_cases l hl]
      rw [ite_eq_left hl0]
      exact ⟨fun _ => v.property.1, fun hv => le_trans hl0 hv⟩
    · rw [clampUnit_eq_left_cases l hl]
      simp [hl0]
  have hrightLe (v : I) : (v : ℝ) ≤ r ↔ (v : ℝ) ≤ (clampUnit r : ℝ) := by
    by_cases hr1 : 1 ≤ r
    · rw [clampUnit_eq_right_cases r hr]
      rw [ite_eq_left hr1]
      exact ⟨fun _ => v.property.2, fun hv => le_trans hv hr1⟩
    · rw [clampUnit_eq_right_cases r hr]
      simp [hr1]
  constructor
  · rintro ⟨huL, huR, hstrict⟩
    refine ⟨hleftStrict.mp huL, hrightStrict.mp huR, fun v hvL hvR hvne => ?_⟩
    exact hstrict v ((hleftLe v).mpr hvL) ((hrightLe v).mpr hvR) hvne
  · rintro ⟨huL, huR, hstrict⟩
    refine ⟨hleftStrict.mpr huL, hrightStrict.mpr huR, fun v hvL hvR hvne => ?_⟩
    exact hstrict v ((hleftLe v).mp hvL) ((hrightLe v).mp hvR) hvne

theorem affineCellPoint_coe (a c u : I) :
    (affineCellPoint a c u : ℝ) =
      (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ) := by
  unfold affineCellPoint
  have harg : (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ) ∈ Set.Icc 0 1 := by
    constructor <;> nlinarith [a.property.1, a.property.2,
      c.property.1, c.property.2, u.property.1, u.property.2]
  exact congrArg Subtype.val (Set.projIcc_of_mem (h := zero_le_one) harg)

theorem strictMono_affineCellPoint (a c : I) (hac : a < c) :
    StrictMono (affineCellPoint a c) := by
  intro u v huv
  have hacR : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
  have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hreal : (affineCellPoint a c u : ℝ) < (affineCellPoint a c v : ℝ) := by
    rw [affineCellPoint_coe, affineCellPoint_coe]
    nlinarith [hacR, huvR]
  exact Subtype.mk_lt_mk.mpr hreal

theorem affineCellPoint_surjectiveOn_Icc {a c x : I} (hac : a < c)
    (hax : a ≤ x) (hxc : x ≤ c) :
    ∃ u : I, affineCellPoint a c u = x := by
  have hacR : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
  have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
  have hxcR : (x : ℝ) ≤ (c : ℝ) := by exact_mod_cast hxc
  have hden : 0 < (c : ℝ) - (a : ℝ) := sub_pos.mpr hacR
  let u : I := ⟨((x : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr haxR) hden.le
    · rw [div_le_one hden]
      linarith⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  rw [affineCellPoint_coe]
  dsimp [u]
  field_simp
  ring

theorem affineCellPoint_zero (a c : I) : affineCellPoint a c 0 = a := by
  apply Subtype.ext
  rw [affineCellPoint_coe]
  simp

theorem affineCellPoint_one (a c : I) : affineCellPoint a c 1 = c := by
  apply Subtype.ext
  rw [affineCellPoint_coe]
  norm_num
theorem subExcursion_lt_iff_affineParent
    (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ) (u v : I) :
    LISPowerLaw.subExcursion f a c hac h u <
        LISPowerLaw.subExcursion f a c hac h v ↔
      f (affineCellPoint a c u) < f (affineCellPoint a c v) := by
  have hden : 0 < Real.sqrt ((c : ℝ) - (a : ℝ)) :=
    Real.sqrt_pos.2 (sub_pos.mpr (by exact_mod_cast hac))
  have hu : (affineCellPoint a c u : ℝ) =
      (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ) := affineCellPoint_coe a c u
  have hv : (affineCellPoint a c v : ℝ) =
      (1 - (v : ℝ)) * (a : ℝ) + (v : ℝ) * (c : ℝ) := affineCellPoint_coe a c v
  have hpath (w : I) : LISPowerLaw.subExcursion f a c hac h w =
      (f (affineCellPoint a c w) - h) / Real.sqrt ((c : ℝ) - (a : ℝ)) := by
    unfold LISPowerLaw.subExcursion
    have hp : (⟨(1 - (w : ℝ)) * (a : ℝ) + (w : ℝ) * (c : ℝ), by
        have := a.property.1
        have := a.property.2
        have := c.property.1
        have := c.property.2
        have := w.property.1
        have := w.property.2
        constructor <;> nlinarith⟩ : I) = affineCellPoint a c w := by
      apply Subtype.ext
      exact (affineCellPoint_coe a c w).symm
    rw [hp]
  rw [hpath u, hpath v, div_lt_div_iff_of_pos_right hden]
  exact sub_lt_sub_iff_right h

theorem isUniqueMinOn_subExcursion_iff_parentInterval
    (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ)
    (l r u : I) :
    IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h) (l : ℝ) (r : ℝ) u ↔
      IsUniqueMinOn f (affineCellPoint a c l) (affineCellPoint a c r)
        (affineCellPoint a c u) := by
  let P : I → I := affineCellPoint a c
  have hmono : StrictMono P := strictMono_affineCellPoint a c hac
  have hbase : (a : ℝ) ≤ (P l : ℝ) := by
    rw [affineCellPoint_coe]
    calc
      (a : ℝ) ≤ (a : ℝ) + (l : ℝ) * ((c : ℝ) - (a : ℝ)) := by
        exact le_add_of_nonneg_right (mul_nonneg l.property.1 (sub_nonneg.mpr (by exact_mod_cast hac.le)))
      _ = (1 - (l : ℝ)) * (a : ℝ) + (l : ℝ) * (c : ℝ) := by ring
  have htop : (P r : ℝ) ≤ (c : ℝ) := by
    rw [affineCellPoint_coe]
    calc
      (1 - (r : ℝ)) * (a : ℝ) + (r : ℝ) * (c : ℝ) =
          (a : ℝ) + (r : ℝ) * ((c : ℝ) - (a : ℝ)) := by ring
      _ ≤ (a : ℝ) + 1 * ((c : ℝ) - (a : ℝ)) := by
        gcongr
        · exact sub_nonneg.mpr (by exact_mod_cast hac.le)
        · exact r.property.2
      _ = (c : ℝ) := by ring
  constructor
  · rintro ⟨hlu, hur, hstrict⟩
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast hmono hlu
    · exact_mod_cast hmono hur
    · intro z hzl hzr hzne
      have hza : a ≤ z := le_trans hbase hzl
      have hzc : z ≤ c := le_trans hzr htop
      obtain ⟨v, hv⟩ := affineCellPoint_surjectiveOn_Icc hac hza hzc
      have hleft : l ≤ v := by
        by_contra hnot
        have hvlt : v < l := lt_of_not_ge hnot
        have : P v < P l := hmono hvlt
        change P l ≤ z at hzl
        rw [← hv] at hzl
        exact not_lt_of_ge hzl this
      have hright : v ≤ r := by
        by_contra hnot
        have hvgt : r < v := lt_of_not_ge hnot
        have : P r < P v := hmono hvgt
        change z ≤ P r at hzr
        rw [← hv] at hzr
        exact not_lt_of_ge hzr this
      have hvne : v ≠ u := by
        intro heq
        apply hzne
        rw [← hv, heq]
      have hchild := hstrict v hleft hright hvne
      have hparent := (subExcursion_lt_iff_affineParent f a c hac h u v).mp hchild
      rw [← hv]
      exact hparent
  · rintro ⟨hlu, hur, hstrict⟩
    refine ⟨?_, ?_, ?_⟩
    · have hlu' : l < u := by
        by_contra hnot
        have hle : u ≤ l := le_of_not_gt hnot
        exact (not_lt_of_ge (hmono.monotone hle)) hlu
      exact_mod_cast hlu'
    · have hur' : u < r := by
        by_contra hnot
        have hle : r ≤ u := le_of_not_gt hnot
        exact (not_lt_of_ge (hmono.monotone hle)) hur
      exact_mod_cast hur'
    · intro v hvl hvr hvne
      have hPlv : P l ≤ P v := hmono.monotone hvl
      have hPvr : P v ≤ P r := hmono.monotone hvr
      have hPvu : P v ≠ P u := fun hEq => hvne (hmono.injective hEq)
      exact (subExcursion_lt_iff_affineParent f a c hac h u v).mpr
        (hstrict (P v) hPlv hPvr hPvu)

/-- A rational-interval minimum of a normalized child is exactly the parent minimum on the
clipped affine image of that interval. -/
theorem isUniqueMinOn_subExcursion_iff_parentClippedInterval
    (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ)
    (l r : ℝ) (u : I) (hu : u ∈ Set.Ioo (0 : I) 1)
    (hl : l < 1) (hr : 0 < r) :
    IsUniqueMinOn (LISPowerLaw.subExcursion f a c hac h) l r u ↔
      IsUniqueMinOn f
        (affineCellPoint a c (clampUnit l))
        (affineCellPoint a c (clampUnit r))
        (affineCellPoint a c u) := by
  rw [isUniqueMinOn_clippedInterval_iff
    (LISPowerLaw.subExcursion f a c hac h) l r u hu hl hr]
  exact isUniqueMinOn_subExcursion_iff_parentInterval f a c hac h
    (clampUnit l) (clampUnit r) u

end LISPowerLaw.Proofs.StrongBranching

end
