module

public import LISPowerLaw.Proofs.Regularity.BrownianMinima
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.Regularity.Core

/-! Rational interval minima detect distinct values of interior local minima. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.Regularity

/-- The point of the unit interval represented by a rational number in `[0,1]`. -/
def rationalUnitPoint (q : ℚ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : I :=
  ⟨(q : ℝ), ⟨by exact_mod_cast hq₀, by exact_mod_cast hq₁⟩⟩

/-- Regard a nonnegative time at most one as a point of the unit interval. -/
def nnrealUnitPoint (t : ℝ≥0) (ht : t ≤ 1) : I :=
  ⟨(t : ℝ), ⟨by positivity, by exact_mod_cast ht⟩⟩

/-- Infimum of a continuous path over a closed interval with rational endpoints. -/
noncomputable def continuousRationalIntervalInf (f : C(I, ℝ)) (p q : ℚ)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (_hpq : p ≤ q) : ℝ :=
  sInf (Set.range fun t : Set.Icc (rationalEndpointNNReal p hp₀)
    (rationalEndpointNNReal q hq₀) =>
      f (nnrealUnitPoint t.1 (by
        have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
        have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
        exact_mod_cast htq.trans hq1R)))

set_option linter.style.haveILetI false in
/-- A rational closed-interval infimum is a measurable function of a continuous path. -/
theorem measurable_continuousRationalIntervalInf (p q : ℚ)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hpq : p ≤ q) :
    Measurable (fun f : C(I, ℝ) =>
      continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq) := by
  let a : ℝ≥0 := rationalEndpointNNReal p hp₀
  let b : ℝ≥0 := rationalEndpointNNReal q hq₀
  have hab : a ≤ b := by
    change (p : ℝ) ≤ q
    exact_mod_cast hpq
  let K := Set.Icc a b
  letI : Nonempty K := ⟨⟨a, ⟨le_rfl, hab⟩⟩⟩
  have hv : Continuous fun t : K => nnrealUnitPoint t.1 (by
      have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast htq.trans hq1R) := by
    apply Continuous.subtype_mk
    exact NNReal.continuous_coe.comp continuous_subtypeVal
  let u : C(K, I) := ⟨fun t => nnrealUnitPoint t.1 (by
      have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast htq.trans hq1R), hv⟩
  have hpre : Continuous (⇑(ContinuousMap.compRightAlgHom ℝ ℝ u)) :=
    ContinuousMap.compRightAlgHom_continuous (R := ℝ) (A := ℝ) u
  have hmeas := measurable_continuousMap_iInf.comp hpre.measurable
  change Measurable (fun f : C(I, ℝ) =>
    sInf (Set.range fun t : K => f (u t))) at hmeas
  simpa [continuousRationalIntervalInf, K, a, b, u, nnrealUnitPoint] using hmeas

/-- Totalized rational interval infimum, used to state a countable path event without carrying
endpoint-bound proofs through its quantifiers. -/
noncomputable def rationalIntervalInfTotal (f : C(I, ℝ)) (p q : ℚ) : ℝ :=
  if h : 0 ≤ p ∧ 0 ≤ q ∧ q ≤ 1 ∧ p ≤ q then
    continuousRationalIntervalInf f p q h.1 h.2.1 h.2.2.1 h.2.2.2
  else 0

/-- For fixed rational endpoints, the totalized interval infimum is measurable in the path. -/
theorem measurable_rationalIntervalInfTotal (p q : ℚ) :
    Measurable (fun f : C(I, ℝ) => rationalIntervalInfTotal f p q) := by
  by_cases h : 0 ≤ p ∧ 0 ≤ q ∧ q ≤ 1 ∧ p ≤ q
  · simp only [rationalIntervalInfTotal, dite_eq_left h]
    exact measurable_continuousRationalIntervalInf p q h.1 h.2.1 h.2.2.1 h.2.2.2
  · simp only [rationalIntervalInfTotal, dite_eq_right h]
    exact measurable_const

set_option linter.style.haveILetI false in
/-- The infimum on a rational interval is attained, and is a lower bound at every point of that
interval. -/
theorem exists_attained_rationalIntervalInf (f : C(I, ℝ)) (p q : ℚ)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hpq : p ≤ q) :
    ∃ t : Set.Icc (rationalEndpointNNReal p hp₀) (rationalEndpointNNReal q hq₀),
      continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq =
          f (nnrealUnitPoint t.1 (by
            have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
            have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
            exact_mod_cast htq.trans hq1R)) ∧
      ∀ u : Set.Icc (rationalEndpointNNReal p hp₀) (rationalEndpointNNReal q hq₀),
        f (nnrealUnitPoint t.1 (by
          have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
          have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
          exact_mod_cast htq.trans hq1R)) ≤
        f (nnrealUnitPoint u.1 (by
          have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
          have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
          exact_mod_cast huq.trans hq1R)) := by
  let a : ℝ≥0 := rationalEndpointNNReal p hp₀
  let b : ℝ≥0 := rationalEndpointNNReal q hq₀
  have hab : a ≤ b := by change (p : ℝ) ≤ q; exact_mod_cast hpq
  let K := Set.Icc a b
  letI : Nonempty K := ⟨⟨a, ⟨le_rfl, hab⟩⟩⟩
  have hv : Continuous fun t : K => nnrealUnitPoint t.1 (by
      have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast htq.trans hq1R) := by
    apply Continuous.subtype_mk
    exact NNReal.continuous_coe.comp continuous_subtypeVal
  let g : C(K, ℝ) := ⟨fun t => f (nnrealUnitPoint t.1 (by
      have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast htq.trans hq1R)), f.continuous.comp hv⟩
  obtain ⟨t, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set K).Nonempty) g.continuous.continuousOn
  have hinf : continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq = f (nnrealUnitPoint t.1 (by
      have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast htq.trans hq1R)) := by
    have hmin' : IsMinOn g Set.univ t := hmin
    have heq := sInf_range_eq_of_isMinOn g hmin'
    change sInf (Set.range fun u : K => f (nnrealUnitPoint u.1 (by
      have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast huq.trans hq1R))) = _
    exact heq
  refine ⟨t, hinf, ?_⟩
  intro u
  have hu := hmin (Set.mem_univ u)
  simpa [g] using hu

/-- A minimum on an inner rational interval is also a local minimum when the inner and outer
interval infima agree and the inner interval lies strictly inside the outer one. -/
theorem exists_interior_local_min_of_nested_rational_interval_infs (f : C(I, ℝ))
    (p r s q : ℚ) (hp₀ : 0 ≤ p) (hr₀ : 0 ≤ r) (hs₀ : 0 ≤ s)
    (hq₁ : q ≤ 1) (hpq : p ≤ q) (hrs : r ≤ s)
    (hpr : p < r) (hqs : s < q)
    (heq : continuousRationalIntervalInf f p q hp₀
        (le_trans hp₀ hpq) hq₁ hpq =
      continuousRationalIntervalInf f r s hr₀ hs₀
        (le_trans (le_of_lt hqs) hq₁) hrs) :
    ∃ x : I, (p : ℝ) < x ∧ x < (q : ℝ) ∧
      IsLocalMin (fun t : I => f t) x ∧
      f x = continuousRationalIntervalInf f p q hp₀ (le_trans hp₀ hpq) hq₁ hpq := by
  have hq₀ : 0 ≤ q := le_trans hp₀ hpq
  have hs₁ : s ≤ 1 := le_trans (le_of_lt hqs) hq₁
  have hs₁R : (s : ℝ) ≤ 1 := by exact_mod_cast hs₁
  have hq₁R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
  obtain ⟨t, ht⟩ := exists_attained_rationalIntervalInf f r s hr₀ hs₀ hs₁ hrs
  let xNN : ℝ≥0 := t.1
  have hxNNupper : xNN ≤ 1 := by
    have hxq : (xNN : ℝ) ≤ (s : ℝ) := by exact_mod_cast t.2.2
    exact_mod_cast le_trans hxq hs₁R
  let x : I := nnrealUnitPoint xNN hxNNupper
  have hxleft : (p : ℝ) < (x : ℝ) := by
    change (p : ℝ) < (xNN : ℝ)
    have hinnerleft : (r : ℝ) ≤ (xNN : ℝ) := by exact_mod_cast t.2.1
    exact lt_of_lt_of_le (by exact_mod_cast hpr) hinnerleft
  have hxright : (x : ℝ) < (q : ℝ) := by
    change (xNN : ℝ) < (q : ℝ)
    have hxinner : (xNN : ℝ) ≤ (s : ℝ) := by exact_mod_cast t.2.2
    exact lt_of_le_of_lt hxinner (by exact_mod_cast hqs)
  have hxvalue : f x =
      continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq := by
    have hpoint : nnrealUnitPoint xNN hxNNupper =
        nnrealUnitPoint t.1 (by
          have hts : (t.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast t.2.2
          exact_mod_cast le_trans hts hs₁R) := by
      apply Subtype.ext
      rfl
    calc
      f x = f (nnrealUnitPoint t.1 (by
          have hts : (t.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast t.2.2
          exact_mod_cast le_trans hts hs₁R)) := congrArg f hpoint
      _ = continuousRationalIntervalInf f r s hr₀ hs₀ hs₁ hrs := ht.1.symm
      _ = continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq := heq.symm
  obtain ⟨v, hv⟩ := exists_attained_rationalIntervalInf f p q hp₀ hq₀ hq₁ hpq
  have houter : IsMinOn (fun u : I => f u)
      (Set.Icc (rationalUnitPoint p hp₀ (le_trans hpq hq₁))
        (rationalUnitPoint q hq₀ hq₁)) x := by
    intro u hu
    let uNN : ℝ≥0 := ⟨(u : ℝ), u.2.1⟩
    have hu₀ : rationalEndpointNNReal p hp₀ ≤ uNN := by
      change (p : ℝ) ≤ (u : ℝ)
      exact_mod_cast hu.1
    have huq : uNN ≤ rationalEndpointNNReal q hq₀ := by
      change (u : ℝ) ≤ (q : ℝ)
      exact_mod_cast hu.2
    let uK : Set.Icc (rationalEndpointNNReal p hp₀) (rationalEndpointNNReal q hq₀) :=
      ⟨uNN, ⟨hu₀, huq⟩⟩
    have huupper : uNN ≤ 1 := by exact_mod_cast u.2.2
    have hpoint : nnrealUnitPoint uNN huupper = u := by
      apply Subtype.ext
      rfl
    have hvle := hv.2 uK
    calc
      f x = continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq := hxvalue
      _ = f (nnrealUnitPoint v.1 (by
          have hvq : (v.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast v.2.2
          exact_mod_cast le_trans hvq hq₁R)) := hv.1
      _ ≤ f (nnrealUnitPoint uK.1 (by
          have huq' : (uK.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast uK.2.2
          exact_mod_cast le_trans huq' hq₁R)) := by
            exact hvle
      _ = f u := congrArg f (by
          apply Subtype.ext
          exact congrArg Subtype.val hpoint)
  have hloc : IsLocalMin (fun u : I => f u) x :=
    houter.isLocalMin (Icc_mem_nhds hxleft hxright)
  exact ⟨x, hxleft, hxright, hloc, hxvalue⟩

/-- If a rational interval is contained in a local-minimum neighborhood and contains its center,
its interval infimum is the value at that local minimum. -/
theorem continuousRationalIntervalInf_eq_of_localMinOnBall (f : C(I, ℝ)) (m : I)
    (p q : ℚ) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hpq : p ≤ q)
    (r : ℝ)
    (hball : ∀ u : I, dist (u : ℝ) (m : ℝ) < r → f m ≤ f u)
    (hpm : (p : ℝ) ≤ (m : ℝ)) (hmq : (m : ℝ) ≤ (q : ℝ))
    (hpl : (m : ℝ) - r < (p : ℝ)) (hqr : (q : ℝ) < (m : ℝ) + r) :
    continuousRationalIntervalInf f p q hp₀ hq₀ hq₁ hpq = f m := by
  have hq₀R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
  obtain ⟨t, ht⟩ := exists_attained_rationalIntervalInf f p q hp₀ hq₀ hq₁ hpq
  have htUpper : t.1 ≤ 1 := by
    have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
    exact_mod_cast le_trans htq hq₀R
  let ti : I := nnrealUnitPoint t.1 htUpper
  have htleft : (p : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast t.2.1
  have htright : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
  have hdist : dist (ti : ℝ) (m : ℝ) < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> dsimp [ti, nnrealUnitPoint] <;> linarith
  have hmbounds : (p : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (q : ℝ) := ⟨hpm, hmq⟩
  let mNN : ℝ≥0 := ⟨(m : ℝ), m.2.1⟩
  have hmNNp : rationalEndpointNNReal p hp₀ ≤ mNN := by
    exact_mod_cast hpm
  have hmqNN : mNN ≤ rationalEndpointNNReal q hq₀ := by
    exact_mod_cast hmq
  have hmUpper : mNN ≤ 1 := by exact_mod_cast m.2.2
  let mK : Set.Icc (rationalEndpointNNReal p hp₀) (rationalEndpointNNReal q hq₀) :=
    ⟨mNN, ⟨hmNNp, hmqNN⟩⟩
  have hmPoint : nnrealUnitPoint mNN hmUpper = m := by
    apply Subtype.ext
    change (mNN : ℝ) = (m : ℝ)
    rfl
  have hminle : f ti ≤ f m := by
    have hle := ht.2 mK
    have hpoint : nnrealUnitPoint mK.1 hmUpper = m := hmPoint
    simpa [ti] using hle.trans_eq (congrArg f hpoint)
  have hlemin : f m ≤ f ti := hball ti hdist
  have hval : f ti = f m := le_antisymm hminle hlemin
  exact ht.1.trans hval


/-- A rational witness for two distinct interior local minima with equal values. The outer
intervals contain the inner intervals strictly, so equality of infima makes each minimum an
interior local minimum. -/
def rationalMinTieWitness (f : C(I, ℝ)) (z : Fin 8 → ℚ) : Prop :=
  0 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧ z 2 < z 3 ∧ z 3 < z 4 ∧
  z 4 < z 5 ∧ z 5 < z 6 ∧ z 6 < z 7 ∧ z 7 < 1 ∧
  rationalIntervalInfTotal f (z 0) (z 3) = rationalIntervalInfTotal f (z 1) (z 2) ∧
  rationalIntervalInfTotal f (z 4) (z 7) = rationalIntervalInfTotal f (z 5) (z 6) ∧
  rationalIntervalInfTotal f (z 0) (z 3) = rationalIntervalInfTotal f (z 4) (z 7)

/-- The countable event of a rationally witnessed tie between interior local minima. -/
def HasRationalMinTie (f : C(I, ℝ)) : Prop := ∃ z : Fin 8 → ℚ, rationalMinTieWitness f z

/-- Two distinct equal-valued interior local minima yield a rational nested-interval witness. -/
theorem rationalMinTieWitness_of_equal_interior_localMinima (f : C(I, ℝ))
    {m n : I} (hmn : m < n)
    (hm₀ : 0 < (m : ℝ)) (hn₁ : (n : ℝ) < 1)
    (hm : IsLocalMin (fun t : I => f t) m)
    (hn : IsLocalMin (fun t : I => f t) n) (heq : f m = f n) :
    HasRationalMinTie f := by
  change ∀ᶠ u : I in 𝓝 m, f m ≤ f u at hm
  change ∀ᶠ u : I in 𝓝 n, f n ≤ f u at hn
  obtain ⟨rm, hrm, hballm⟩ := Metric.mem_nhds_iff.mp hm
  obtain ⟨rn, hrn, hballn⟩ := Metric.mem_nhds_iff.mp hn
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  let δ : ℝ := min (rm / 4) (min (rn / 4)
    (min (((n : ℝ) - (m : ℝ)) / 8)
      (min ((m : ℝ) / 4) ((1 - (n : ℝ)) / 4))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδrm : 2 * δ < rm := by
    have hle : δ ≤ rm / 4 := by dsimp [δ]; exact min_le_left _ _
    linarith [hrm]
  have hδrn : 2 * δ < rn := by
    have hle : δ ≤ rn / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hrn]
  have hδm : 2 * δ < (m : ℝ) := by
    have hle : δ ≤ (m : ℝ) / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [hm₀]
  have hδn : 2 * δ < 1 - (n : ℝ) := by
    have hle : δ ≤ (1 - (n : ℝ)) / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith [hn₁]
  have hδgap : 4 * δ < (n : ℝ) - (m : ℝ) := by
    have hle : δ ≤ ((n : ℝ) - (m : ℝ)) / 8 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (min_le_left _ _))
    linarith
  obtain ⟨p0, hp0l, hp0u⟩ := exists_rat_btwn
    (show (m : ℝ) - 2 * δ < (m : ℝ) - δ by linarith [hδ])
  obtain ⟨p1, hp1l, hp1u⟩ := exists_rat_btwn
    (show (m : ℝ) - δ < (m : ℝ) by linarith [hδ])
  obtain ⟨p2, hp2l, hp2u⟩ := exists_rat_btwn
    (show (m : ℝ) < (m : ℝ) + δ by linarith [hδ])
  obtain ⟨p3, hp3l, hp3u⟩ := exists_rat_btwn
    (show (m : ℝ) + δ < (m : ℝ) + 2 * δ by linarith [hδ])
  obtain ⟨p4, hp4l, hp4u⟩ := exists_rat_btwn
    (show (n : ℝ) - 2 * δ < (n : ℝ) - δ by linarith [hδ])
  obtain ⟨p5, hp5l, hp5u⟩ := exists_rat_btwn
    (show (n : ℝ) - δ < (n : ℝ) by linarith [hδ])
  obtain ⟨p6, hp6l, hp6u⟩ := exists_rat_btwn
    (show (n : ℝ) < (n : ℝ) + δ by linarith [hδ])
  obtain ⟨p7, hp7l, hp7u⟩ := exists_rat_btwn
    (show (n : ℝ) + δ < (n : ℝ) + 2 * δ by linarith [hδ])
  have hp0posR : (0 : ℝ) < (p0 : ℝ) := by linarith [hp0l, hδm]
  have hp0pos : 0 < p0 := by exact_mod_cast hp0posR
  have hp0m : (p0 : ℝ) < (m : ℝ) := lt_trans hp0u (by linarith [hδ])
  have hp1m : (p1 : ℝ) < (m : ℝ) := hp1u
  have hm2 : (m : ℝ) < (p2 : ℝ) := hp2l
  have hm3 : (m : ℝ) < (p3 : ℝ) := lt_trans (by linarith [hδ]) hp3l
  have hp3n : (p3 : ℝ) < (p4 : ℝ) := by
    have hp3bound : (p3 : ℝ) < (m : ℝ) + 2 * δ := hp3u
    have hp4bound : (n : ℝ) - 2 * δ < (p4 : ℝ) := hp4l
    linarith [hδgap]
  have hn4 : (p4 : ℝ) < (n : ℝ) := lt_trans hp4u (by linarith [hδ])
  have hn5 : (p5 : ℝ) < (n : ℝ) := hp5u
  have hn6 : (n : ℝ) < (p6 : ℝ) := hp6l
  have hn7 : (n : ℝ) < (p7 : ℝ) := lt_trans (by linarith [hδ]) hp7l
  have hp7one : (p7 : ℝ) < 1 := by linarith [hp7u, hδn]
  have hp7oneQ : p7 < 1 := by exact_mod_cast hp7one
  have hballm' : ∀ u : I, dist (u : ℝ) (m : ℝ) < rm → f m ≤ f u := by
    intro u hu
    exact hballm (Metric.mem_ball.mpr hu)
  have hballn' : ∀ u : I, dist (u : ℝ) (n : ℝ) < rn → f n ≤ f u := by
    intro u hu
    exact hballn (Metric.mem_ball.mpr hu)
  have h0 : 0 ≤ p0 := le_of_lt hp0pos
  have h3posR : (0 : ℝ) < (p3 : ℝ) := lt_trans (by exact_mod_cast hm₀) hm3
  have h3 : 0 ≤ p3 := by exact_mod_cast h3posR.le
  have h7posR : (0 : ℝ) < (p7 : ℝ) := lt_trans (by exact_mod_cast hm₀) (lt_trans hmnR hn7)
  have h7 : 0 ≤ p7 := by exact_mod_cast h7posR.le
  have h01 : p0 ≤ p3 := by exact_mod_cast (hp0m.le.trans hm3.le : (p0 : ℝ) ≤ p3)
  have h47 : p4 ≤ p7 := by exact_mod_cast (hn4.le.trans hn7.le : (p4 : ℝ) ≤ p7)
  have h3oneR : (p3 : ℝ) ≤ 1 := by linarith [hp3u, hδgap, hmnR, hn₁]
  have h3one : p3 ≤ 1 := by exact_mod_cast h3oneR
  have h7leone : p7 ≤ 1 := by exact_mod_cast hp7one.le
  have h4nonnegR : (0 : ℝ) ≤ (p4 : ℝ) := by linarith [hp4l, hδm, hm₀, hmnR]
  have h4nonneg : 0 ≤ p4 := by exact_mod_cast h4nonnegR
  have h2nonnegR : (0 : ℝ) ≤ (p2 : ℝ) := (le_of_lt hm₀).trans hm2.le
  have h2nonneg : 0 ≤ p2 := by exact_mod_cast h2nonnegR
  have h1nonnegR : (0 : ℝ) ≤ (p1 : ℝ) := by linarith [hp1l, hδm, hm₀]
  have h1nonneg : 0 ≤ p1 := by exact_mod_cast h1nonnegR
  have h5nonnegR : (0 : ℝ) ≤ (p5 : ℝ) := by linarith [hp5l, hδm, hm₀, hmnR]
  have h5nonneg : 0 ≤ p5 := by exact_mod_cast h5nonnegR
  have hn0 : 0 < (n : ℝ) := lt_trans hm₀ hmnR
  have h6nonnegR : (0 : ℝ) ≤ (p6 : ℝ) := (le_of_lt hn0).trans hn6.le
  have h6nonneg : 0 ≤ p6 := by exact_mod_cast h6nonnegR
  have hp1le2 : p1 ≤ p2 := by
    exact_mod_cast (le_trans (le_of_lt hp1m) (le_of_lt hm2) : (p1 : ℝ) ≤ (p2 : ℝ))
  have hp5le6 : p5 ≤ p6 := by
    exact_mod_cast (le_trans (le_of_lt hn5) (le_of_lt hn6) : (p5 : ℝ) ≤ (p6 : ℝ))
  have h2leoneR : (p2 : ℝ) ≤ 1 := by linarith [hp2u, hδgap, hmnR, hn₁]
  have h2leone : p2 ≤ 1 := by exact_mod_cast h2leoneR
  have h6leoneR : (p6 : ℝ) ≤ 1 := by linarith [hp6u, hδn, hn₁]
  have h6leone : p6 ≤ 1 := by exact_mod_cast h6leoneR
  have hinfm_outer : continuousRationalIntervalInf f p0 p3 h0 h3 h3one h01 = f m := by
    apply continuousRationalIntervalInf_eq_of_localMinOnBall f m p0 p3 h0 h3 h3one h01 rm
      hballm' (le_of_lt hp0m) hm3.le ?_ ?_
    · have hp0bound : (m : ℝ) - 2 * δ < (p0 : ℝ) := hp0l
      linarith [hδrm]
    · have hp3bound : (p3 : ℝ) < (m : ℝ) + 2 * δ := hp3u
      linarith [hδrm]
  have hinfm_inner : continuousRationalIntervalInf f p1 p2 h1nonneg h2nonneg
      h2leone hp1le2 = f m := by
    apply continuousRationalIntervalInf_eq_of_localMinOnBall f m p1 p2
      h1nonneg h2nonneg h2leone hp1le2 rm hballm'
      (le_of_lt hp1m) hm2.le ?_ ?_
    · have hp1bound : (m : ℝ) - δ < (p1 : ℝ) := hp1l
      linarith [hδrm]
    · have hp2bound : (p2 : ℝ) < (m : ℝ) + δ := hp2u
      linarith [hδrm]
  have hinfn_outer : continuousRationalIntervalInf f p4 p7 h4nonneg h7 h7leone h47 = f n := by
    apply continuousRationalIntervalInf_eq_of_localMinOnBall f n p4 p7 h4nonneg h7 h7leone h47 rn
      hballn' (le_of_lt hn4) hn7.le ?_ ?_
    · have hp4bound : (n : ℝ) - 2 * δ < (p4 : ℝ) := hp4l
      linarith [hδrn]
    · have hp7bound : (p7 : ℝ) < (n : ℝ) + 2 * δ := hp7u
      linarith [hδrn]
  have hinfn_inner : continuousRationalIntervalInf f p5 p6 h5nonneg h6nonneg
      h6leone hp5le6 = f n := by
    apply continuousRationalIntervalInf_eq_of_localMinOnBall f n p5 p6
      h5nonneg h6nonneg h6leone hp5le6 rn hballn'
      (le_of_lt hn5) hn6.le ?_ ?_
    · have hp5bound : (n : ℝ) - δ < (p5 : ℝ) := hp5l
      linarith [hδrn]
    · have hp6bound : (p6 : ℝ) < (n : ℝ) + δ := hp6u
      linarith [hδrn]
  let z : Fin 8 → ℚ := fun i =>
    if i.val = 0 then p0 else if i.val = 1 then p1 else if i.val = 2 then p2 else
    if i.val = 3 then p3 else if i.val = 4 then p4 else if i.val = 5 then p5 else
    if i.val = 6 then p6 else p7
  have hz0 : z 0 = p0 := by simp [z]
  have hz1 : z 1 = p1 := by simp [z]
  have hz2 : z 2 = p2 := by simp [z]
  have hz3 : z 3 = p3 := by simp [z]
  have hz4 : z 4 = p4 := by simp [z]
  have hz5 : z 5 = p5 := by simp [z]
  have hz6 : z 6 = p6 := by simp [z]
  have hz7 : z 7 = p7 := by simp [z]
  refine ⟨z, ?_⟩
  unfold rationalMinTieWitness
  rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
  refine ⟨hp0pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp7oneQ, ?_, ?_, ?_⟩
  · exact_mod_cast lt_trans hp0u hp1l
  · exact_mod_cast lt_trans hp1u hp2l
  · exact_mod_cast lt_trans hp2u hp3l
  · exact_mod_cast hp3n
  · exact_mod_cast lt_trans hp4u hp5l
  · exact_mod_cast lt_trans hp5u hp6l
  · exact_mod_cast lt_trans hp6u hp7l
  · calc
      rationalIntervalInfTotal f p0 p3 = continuousRationalIntervalInf f p0 p3 h0 h3 h3one h01 := by
        simp [rationalIntervalInfTotal, h0, h3, h3one, h01]
      _ = f m := hinfm_outer
      _ = f n := heq
      _ = f m := heq.symm
      _ = continuousRationalIntervalInf f p1 p2 h1nonneg h2nonneg h2leone hp1le2 := hinfm_inner.symm
      _ = rationalIntervalInfTotal f p1 p2 := by
        simp [rationalIntervalInfTotal, h1nonneg, h2nonneg, h2leone, hp1le2]
  · calc
      rationalIntervalInfTotal f p4 p7 = continuousRationalIntervalInf f p4 p7 h4nonneg h7 h7leone h47 := by
        simp [rationalIntervalInfTotal, h4nonneg, h7, h7leone, h47]
      _ = f n := hinfn_outer
      _ = continuousRationalIntervalInf f p5 p6 h5nonneg h6nonneg h6leone hp5le6 := hinfn_inner.symm
      _ = rationalIntervalInfTotal f p5 p6 := by
        simp [rationalIntervalInfTotal, h5nonneg, h6nonneg, h6leone, hp5le6]
  · calc
      rationalIntervalInfTotal f p0 p3 = continuousRationalIntervalInf f p0 p3 h0 h3 h3one h01 := by
        simp [rationalIntervalInfTotal, h0, h3, h3one, h01]
      _ = f m := hinfm_outer
      _ = f n := heq
      _ = continuousRationalIntervalInf f p4 p7 h4nonneg h7 h7leone h47 := hinfn_outer.symm
      _ = rationalIntervalInfTotal f p4 p7 := by
        simp [rationalIntervalInfTotal, h4nonneg, h7, h7leone, h47]

/-- Avoiding the rational tie event implies the strict-distinct interior local-minimum property. -/
theorem hasStrictDistinctInteriorLocalMinima_of_not_hasRationalMinTie
    (f : C(I, ℝ)) (hnot : ¬ HasRationalMinTie f) :
    HasStrictDistinctInteriorLocalMinima f := by
  apply hasStrictDistinctInteriorLocalMinima_of_distinctValues f
  intro m n hm₀ hm₁ hn₀ hn₁ hm hn hmn
  by_contra hne
  have heq : f m = f n := hne
  rcases lt_or_gt_of_ne hmn with hmn' | hnm'
  · exact hnot (rationalMinTieWitness_of_equal_interior_localMinima
      f hmn' hm₀ hn₁ hm hn heq)
  · exact hnot (rationalMinTieWitness_of_equal_interior_localMinima
      f hnm' hn₀ hm₁ hn hm heq.symm)

/-- The rationally witnessed interior-minimum tie event is measurable in continuous path space. -/
theorem measurableSet_hasRationalMinTie :
    MeasurableSet {f : C(I, ℝ) | HasRationalMinTie f} := by
  rw [show {f : C(I, ℝ) | HasRationalMinTie f} =
      ⋃ z : Fin 8 → ℚ, {f | rationalMinTieWitness f z} by
        ext f
        simp [HasRationalMinTie]]
  apply MeasurableSet.iUnion
  intro z
  by_cases hz : 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧ z 2 < z 3 ∧ z 3 < z 4 ∧
      z 4 < z 5 ∧ z 5 < z 6 ∧ z 6 < z 7 ∧ z 7 < 1
  · have h01 := measurable_rationalIntervalInfTotal (z 0) (z 3)
    have h12 := measurable_rationalIntervalInfTotal (z 1) (z 2)
    have h47 := measurable_rationalIntervalInfTotal (z 4) (z 7)
    have h56 := measurable_rationalIntervalInfTotal (z 5) (z 6)
    rw [show {f : C(I, ℝ) | rationalMinTieWitness f z} =
      {f | rationalIntervalInfTotal f (z 0) (z 3) = rationalIntervalInfTotal f (z 1) (z 2)} ∩
        ({f | rationalIntervalInfTotal f (z 4) (z 7) = rationalIntervalInfTotal f (z 5) (z 6)} ∩
          {f | rationalIntervalInfTotal f (z 0) (z 3) = rationalIntervalInfTotal f (z 4) (z 7)}) by
        ext f
        simp [rationalMinTieWitness, hz]]
    exact (measurableSet_eq_fun h01 h12).inter
      ((measurableSet_eq_fun h47 h56).inter (measurableSet_eq_fun h01 h47))
  · have hfalse : ∀ f : C(I, ℝ), ¬ rationalMinTieWitness f z := by
      intro f hf
      exact hz ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
        hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.2.2.1⟩
    rw [show {f : C(I, ℝ) | rationalMinTieWitness f z} = ∅ by
      ext f
      simp [hfalse f]]
    exact MeasurableSet.empty

/-- A nested rational tie witness forces two distinct equal-valued interior local minima. -/
theorem rationalMinTieWitness_not_hasStrictDistinctInteriorLocalMinima
    (f : C(I, ℝ)) (z : Fin 8 → ℚ)
    (hz : rationalMinTieWitness f z) :
    ¬ HasStrictDistinctInteriorLocalMinima f := by
  rcases hz with ⟨h0, h01, h12, h23, h34, h45, h56, h67, h7one,
    hinner₁, hinner₂, houterEq⟩
  have h03 : z 0 ≤ z 3 := (lt_trans h01 (lt_trans h12 h23)).le
  have h47 : z 4 ≤ z 7 := (lt_trans h45 (lt_trans h56 h67)).le
  have h03lt1 : z 3 < 1 := lt_trans h34 (lt_trans h45
    (lt_trans h56 (lt_trans h67 h7one)))
  have h03one : z 3 ≤ 1 := h03lt1.le
  have h23one : z 2 ≤ 1 := (lt_trans h23 h03lt1).le
  have h47one : z 7 ≤ 1 := h7one.le
  have h1nonneg : 0 ≤ z 1 := le_trans h0.le h01.le
  have h2nonneg : 0 ≤ z 2 := le_trans h1nonneg h12.le
  have hvalid03 : 0 ≤ z 0 ∧ 0 ≤ z 3 ∧ z 3 ≤ 1 ∧ z 0 ≤ z 3 :=
    ⟨h0.le, le_trans h0.le h03, h03one, h03⟩
  have hvalid12 : 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ 1 ∧ z 1 ≤ z 2 :=
    ⟨h1nonneg, h2nonneg, h23one, h12.le⟩
  have htotal03 : rationalIntervalInfTotal f (z 0) (z 3) =
      continuousRationalIntervalInf f (z 0) (z 3) h0.le
        (le_trans h0.le h03) h03one h03 := by
    simp [rationalIntervalInfTotal, hvalid03]
  have htotal12 : rationalIntervalInfTotal f (z 1) (z 2) =
      continuousRationalIntervalInf f (z 1) (z 2) h1nonneg
        (le_trans h1nonneg h12.le) h23one h12.le := by
    simp [rationalIntervalInfTotal, hvalid12]
  have h12eq : continuousRationalIntervalInf f (z 0) (z 3)
      h0.le (le_trans h0.le h03) h03one h03 =
    continuousRationalIntervalInf f (z 1) (z 2)
      h1nonneg (le_trans h1nonneg h12.le)
      h23one h12.le := by
    calc
      _ = rationalIntervalInfTotal f (z 0) (z 3) := htotal03.symm
      _ = rationalIntervalInfTotal f (z 1) (z 2) := hinner₁
      _ = _ := htotal12
  obtain ⟨x, hx₀, hx₁, hxlocal, hxval⟩ :=
    exists_interior_local_min_of_nested_rational_interval_infs f
      (z 0) (z 1) (z 2) (z 3) h0.le (le_trans h0.le h01.le)
      (le_trans (le_trans h0.le h01.le) h12.le) h03one
      h03 h12.le h01 h23 h12eq
  have h45one : z 5 ≤ 1 := (lt_trans h56 (lt_trans h67 h7one)).le
  have h56one : z 6 ≤ 1 := (lt_trans h67 h7one).le
  have h4nonneg : 0 ≤ z 4 := le_trans h0.le (le_trans h03 h34.le)
  have h4pos : 0 < z 4 := lt_trans h0 (lt_trans h01 (lt_trans h12 (lt_trans h23 h34)))
  have h5nonneg : 0 ≤ z 5 := le_trans h4nonneg h45.le
  have h6nonneg : 0 ≤ z 6 := le_trans h5nonneg h56.le
  have hvalid47 : 0 ≤ z 4 ∧ 0 ≤ z 7 ∧ z 7 ≤ 1 ∧ z 4 ≤ z 7 :=
    ⟨h4nonneg, le_trans h4nonneg h47, h47one, h47⟩
  have hvalid56 : 0 ≤ z 5 ∧ 0 ≤ z 6 ∧ z 6 ≤ 1 ∧ z 5 ≤ z 6 :=
    ⟨h5nonneg, h6nonneg, h56one, h56.le⟩
  have htotal47 : rationalIntervalInfTotal f (z 4) (z 7) =
      continuousRationalIntervalInf f (z 4) (z 7) h4nonneg
        (le_trans h4nonneg h47) h47one h47 := by
    simp [rationalIntervalInfTotal, hvalid47]
  have htotal56 : rationalIntervalInfTotal f (z 5) (z 6) =
      continuousRationalIntervalInf f (z 5) (z 6) h5nonneg
        (le_trans h5nonneg h56.le) h56one h56.le := by
    simp [rationalIntervalInfTotal, hvalid56]
  have h47eq : continuousRationalIntervalInf f (z 4) (z 7)
      h4nonneg (le_trans h4nonneg h47) h47one h47 =
    continuousRationalIntervalInf f (z 5) (z 6)
      h5nonneg (le_trans h5nonneg h56.le) h56one h56.le := by
    calc
      _ = rationalIntervalInfTotal f (z 4) (z 7) := htotal47.symm
      _ = rationalIntervalInfTotal f (z 5) (z 6) := hinner₂
      _ = _ := htotal56
  obtain ⟨y, hy₀, hy₁, hylocal, hyval⟩ :=
    exists_interior_local_min_of_nested_rational_interval_infs f
      (z 4) (z 5) (z 6) (z 7) h4nonneg h5nonneg h6nonneg h47one
      h47 h56.le h45 h67 h47eq
  have houterEq' : continuousRationalIntervalInf f (z 0) (z 3)
      h0.le (le_trans h0.le h03) h03one h03 =
    continuousRationalIntervalInf f (z 4) (z 7)
      h4nonneg (le_trans h4nonneg h47) h47one h47 := by
    calc
      _ = rationalIntervalInfTotal f (z 0) (z 3) := htotal03.symm
      _ = rationalIntervalInfTotal f (z 4) (z 7) := houterEq
      _ = _ := htotal47
  have hxy : x < y := by
    have hxreal : (x : ℝ) < (z 3 : ℝ) := hx₁
    have hzy : (z 4 : ℝ) < (y : ℝ) := hy₀
    have hgap : (z 3 : ℝ) < (z 4 : ℝ) := by exact_mod_cast h34
    exact_mod_cast lt_trans hxreal (lt_trans hgap hzy)
  have heqxy : f x = f y := hxval.trans (houterEq'.trans hyval.symm)
  have h03lt1R : (z 3 : ℝ) < 1 := by exact_mod_cast h03lt1
  have h4posR : 0 < (z 4 : ℝ) := by exact_mod_cast h4pos
  have h7oneR : (z 7 : ℝ) < 1 := by exact_mod_cast h7one
  have hxone : (x : ℝ) < 1 := lt_trans hx₁ h03lt1R
  have hypositive : 0 < (y : ℝ) := lt_trans h4posR hy₀
  have hyone : (y : ℝ) < 1 := lt_trans hy₁ h7oneR
  have hxpositive : 0 < (x : ℝ) := lt_trans (by exact_mod_cast h0) hx₀
  intro hstrict
  exact (hstrict.2 x y hxpositive hxone
    hypositive hyone hxlocal hylocal (ne_of_lt hxy)) heqxy

/-- The countable rational tie event is contained in the failure of the path regularity property. -/
theorem hasRationalMinTie_not_hasStrictDistinctInteriorLocalMinima
    (f : C(I, ℝ)) (h : HasRationalMinTie f) :
    ¬ HasStrictDistinctInteriorLocalMinima f := by
  obtain ⟨z, hz⟩ := h
  exact rationalMinTieWitness_not_hasStrictDistinctInteriorLocalMinima f z hz


set_option linter.style.haveILetI false in
/-- If all disjoint rational interval minima are different, then distinct interior local minima
have different values. The rational intervals are chosen inside the neighborhoods supplied by the
local-minimum hypotheses. -/
theorem distinct_local_min_values_of_rational_interval_infs (f : C(I, ℝ))
    (hsep : ∀ p q r s : ℚ, (hp₀ : 0 < p) → (hpq : p ≤ q) → (hqr : q < r) →
      (hrs : r ≤ s) → (hs₁ : s < 1) →
      continuousRationalIntervalInf f p q (le_of_lt hp₀)
        (le_trans (le_of_lt hp₀) hpq)
        (le_trans (le_of_lt hqr) (le_trans hrs hs₁.le)) hpq ≠
      continuousRationalIntervalInf f r s
        (le_trans (le_of_lt hp₀) (le_trans hpq (le_of_lt hqr)))
        (le_trans (le_of_lt hp₀) (le_trans hpq (le_trans (le_of_lt hqr) hrs)))
        hs₁.le hrs)
    {m n : I} (hmn : m < n)
    (hm₀ : 0 < (m : ℝ)) (hn₁ : (n : ℝ) < 1)
    (hm : IsLocalMin (fun t : I => f t) m)
    (hn : IsLocalMin (fun t : I => f t) n) : f m ≠ f n := by
  change ∀ᶠ u : I in 𝓝 m, f m ≤ f u at hm
  change ∀ᶠ u : I in 𝓝 n, f n ≤ f u at hn
  obtain ⟨rm, hrm, hballm⟩ := Metric.mem_nhds_iff.mp hm
  obtain ⟨rn, hrn, hballn⟩ := Metric.mem_nhds_iff.mp hn
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  let δ : ℝ := min (rm / 2) (min (rn / 2)
    (min (((n : ℝ) - (m : ℝ)) / 4)
      (min ((m : ℝ) / 2) ((1 - (n : ℝ)) / 2))))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδm : δ < (m : ℝ) := by
    dsimp [δ]
    have hle : δ ≤ (m : ℝ) / 2 := by
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [hm₀]
  have hδn : δ < 1 - (n : ℝ) := by
    dsimp [δ]
    have hle : δ ≤ (1 - (n : ℝ)) / 2 := by
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith [hn₁]
  have hδrm : δ < rm := by
    dsimp [δ]
    have hle : δ ≤ rm / 2 := min_le_left _ _
    linarith [hrm]
  have hδrn : δ < rn := by
    dsimp [δ]
    have hle : δ ≤ rn / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hrn]
  have hδgap : δ < ((n : ℝ) - (m : ℝ)) / 2 := by
    dsimp [δ]
    have hle : δ ≤ ((n : ℝ) - (m : ℝ)) / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  obtain ⟨p, hp₀R, hp₁R⟩ := exists_rat_btwn (sub_lt_self (m : ℝ) hδ)
  obtain ⟨q, hq₀R, hq₁R⟩ := exists_rat_btwn (lt_add_of_pos_right (m : ℝ) hδ)
  obtain ⟨r, hr₀R, hr₁R⟩ := exists_rat_btwn (sub_lt_self (n : ℝ) hδ)
  obtain ⟨s, hs₀R, hs₁R⟩ := exists_rat_btwn (lt_add_of_pos_right (n : ℝ) hδ)
  have hp₀ : 0 < p := by exact_mod_cast (lt_trans (sub_pos.mpr hδm) hp₀R)
  have hpq : p ≤ q := by exact_mod_cast (le_of_lt (lt_trans hp₁R hq₀R))
  have hqr : q < r := by
    have hmid : (m : ℝ) + δ < (n : ℝ) - δ := by linarith [hδgap]
    exact_mod_cast (lt_trans hq₁R (lt_trans hmid hr₀R))
  have hrs : r ≤ s := by exact_mod_cast (le_of_lt (lt_trans hr₁R hs₀R))
  have hs₁ : s < 1 := by
    exact_mod_cast (lt_trans hs₁R (by linarith : (n : ℝ) + δ < 1))
  have hp₀' : 0 ≤ p := le_of_lt hp₀
  have hs₁' : s ≤ 1 := hs₁.le
  have hq₀ : 0 ≤ q := by exact_mod_cast le_of_lt (lt_trans hm₀ hq₀R)
  have hq₁R : (q : ℝ) < 1 := by linarith [hq₁R, hδn, hmnR]
  have hq₁ : q ≤ 1 := by exact_mod_cast hq₁R.le
  have hr₀ : 0 ≤ r := by exact_mod_cast le_of_lt (lt_trans (lt_trans hm₀ hq₀R)
    (show (q : ℝ) < (r : ℝ) by exact_mod_cast hqr))
  have hr₁ : r ≤ 1 := le_trans hrs hs₁'
  let a : ℝ≥0 := rationalEndpointNNReal p hp₀'
  let b : ℝ≥0 := rationalEndpointNNReal q hq₀
  let c : ℝ≥0 := rationalEndpointNNReal r hr₀
  have hs₀ : 0 ≤ s := le_trans hr₀ hrs
  let d : ℝ≥0 := rationalEndpointNNReal s hs₀
  have hma : a ≤ ⟨(m : ℝ), m.2.1⟩ := by
    change (p : ℝ) ≤ (m : ℝ)
    exact hp₁R.le
  have hmb : ⟨(m : ℝ), m.2.1⟩ ≤ b := by
    change (m : ℝ) ≤ (q : ℝ)
    exact hq₀R.le
  have hnc : c ≤ ⟨(n : ℝ), n.2.1⟩ := by
    change (r : ℝ) ≤ (n : ℝ)
    exact hr₁R.le
  have hnd : ⟨(n : ℝ), n.2.1⟩ ≤ d := by
    change (n : ℝ) ≤ (s : ℝ)
    exact hs₀R.le
  have hbc : b < c := by
    change (q : ℝ) < (r : ℝ)
    exact_mod_cast hqr
  let K₁ := Set.Icc a b
  let K₂ := Set.Icc c d
  let mNN : ℝ≥0 := ⟨(m : ℝ), m.2.1⟩
  let nNN : ℝ≥0 := ⟨(n : ℝ), n.2.1⟩
  have hmK : mNN ∈ K₁ := ⟨hma, hmb⟩
  have hnK : nNN ∈ K₂ := ⟨hnc, hnd⟩
  letI : Nonempty K₁ := ⟨⟨mNN, hmK⟩⟩
  letI : Nonempty K₂ := ⟨⟨nNN, hnK⟩⟩
  have hminm : ∀ u : K₁, f m ≤
      f (nnrealUnitPoint u.1 (by
        have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
        have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
        exact_mod_cast huq.trans hq1R)) := by
    intro u
    have huL : (p : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast u.2.1
    have huR : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
    let uI : I := nnrealUnitPoint u.1 (by
      have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast huq.trans hq1R)
    have huBall : uI ∈ Metric.ball m rm := by
      apply Metric.mem_ball.mpr
      have hdist : dist uI m = dist (u.1 : ℝ) (m : ℝ) := rfl
      rw [hdist, Real.dist_eq, abs_lt]
      constructor <;> linarith [hp₀R, hq₁R, hδrm]
    simpa [uI, nnrealUnitPoint] using hballm huBall
  have hminn : ∀ u : K₂, f n ≤
      f (nnrealUnitPoint u.1 (by
        have hus : (u.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast u.2.2
        have hs1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs₁'
        exact_mod_cast hus.trans hs1R)) := by
    intro u
    have huL : (r : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast u.2.1
    have huR : (u.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast u.2.2
    let uI : I := nnrealUnitPoint u.1 (by
      have hus : (u.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast u.2.2
      have hs1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs₁'
      exact_mod_cast hus.trans hs1R)
    have huBall : uI ∈ Metric.ball n rn := by
      apply Metric.mem_ball.mpr
      have hdist : dist uI n = dist (u.1 : ℝ) (n : ℝ) := rfl
      rw [hdist, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr₀R, hs₁R, hδrn]
    simpa [uI, nnrealUnitPoint] using hballn huBall
  have hinfm : continuousRationalIntervalInf f p q hp₀' hq₀ hq₁ hpq = f m := by
    unfold continuousRationalIntervalInf
    let g : K₁ → ℝ := fun u => f (nnrealUnitPoint u.1 (by
      have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast huq.trans hq1R))
    have hbound : BddBelow (Set.range g) := ⟨f m, by
      rintro z ⟨u, rfl⟩
      exact hminm u⟩
    have hmem : f m ∈ Set.range g := by
      refine ⟨⟨mNN, hmK⟩, ?_⟩
      have hupper : mNN ≤ 1 := by exact_mod_cast m.2.2
      have hpoint : nnrealUnitPoint mNN hupper = m := by
        apply Subtype.ext
        rfl
      change f (nnrealUnitPoint mNN _) = f m
      exact congrArg f hpoint
    change sInf (Set.range g) = f m
    apply le_antisymm
    · exact csInf_le hbound hmem
    · apply le_csInf (Set.range_nonempty g)
      rintro z ⟨u, rfl⟩
      exact hminm u
  have hinfn : continuousRationalIntervalInf f r s hr₀ hs₀ hs₁' hrs = f n := by
    unfold continuousRationalIntervalInf
    let g : K₂ → ℝ := fun u => f (nnrealUnitPoint u.1 (by
      have hus : (u.1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast u.2.2
      have hs1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs₁'
      exact_mod_cast hus.trans hs1R))
    have hbound : BddBelow (Set.range g) := ⟨f n, by
      rintro z ⟨u, rfl⟩
      exact hminn u⟩
    have hmem : f n ∈ Set.range g := by
      refine ⟨⟨nNN, hnK⟩, ?_⟩
      have hupper : nNN ≤ 1 := by exact_mod_cast n.2.2
      have hpoint : nnrealUnitPoint nNN hupper = n := by
        apply Subtype.ext
        rfl
      change f (nnrealUnitPoint nNN _) = f n
      exact congrArg f hpoint
    change sInf (Set.range g) = f n
    apply le_antisymm
    · exact csInf_le hbound hmem
    · apply le_csInf (Set.range_nonempty g)
      rintro z ⟨u, rfl⟩
      exact hminn u
  have hne := hsep p q r s hp₀ hpq hqr hrs hs₁
  rw [hinfm, hinfn] at hne
  exact hne

/-- The rational interval infimum of the bridge path agrees with the bridge's process-coordinate
definition of that infimum. -/
theorem bridgePath_continuousRationalIntervalInf_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) (ω : Ω) (p q : ℚ)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hpq : p ≤ q) :
    continuousRationalIntervalInf (LISPowerLaw.bridgePath W hcont ω) p q
        hp₀ hq₀ hq₁ hpq =
      brownianBridgeRationalIntervalMinimum (W := W) ω p q hp₀ hpq := by
  unfold continuousRationalIntervalInf LISPowerLaw.Proofs.Regularity.brownianBridgeRationalIntervalMinimum
    LISPowerLaw.Proofs.Regularity.brownianBridgeIntervalMinimum
  apply congrArg sInf
  congr 1
  funext t
  let tI : I := nnrealUnitPoint t.1 (by
      have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
      have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
      exact_mod_cast htq.trans hq1R)
  have htime : (tI : ℝ).toNNReal = t.1 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ tI.2.1]
    rfl
  change W (tI : ℝ).toNNReal ω - (tI : ℝ) * W 1 ω =
    W t.1 ω - (t.1 : ℝ) * W 1 ω
  rw [htime]
  rfl

/-- A Brownian bridge almost surely has no rational witness to equal minima on two separated
outer intervals. In particular, the tie event used to encode local-minimum collisions is null. -/
theorem ae_brownianBridge_not_hasRationalMinTie {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ¬ HasRationalMinTie (LISPowerLaw.bridgePath W hcont ω) := by
  filter_upwards [ae_brownianBridge_all_rational_interval_minima_distinct hW hcont]
    with ω hω
  intro htie
  obtain ⟨z, hz⟩ := htie
  rcases hz with ⟨h0, h01, h12, h23, h34, h45, h56, h67, h7one,
    hinner₁, hinner₂, houterEq⟩
  have hz03 : z 0 ≤ z 3 := (lt_trans h01 (lt_trans h12 h23)).le
  have hz47 : z 4 ≤ z 7 := (lt_trans h45 (lt_trans h56 h67)).le
  have houter₂ : 0 ≤ z 4 := le_trans h0.le (le_trans hz03 h34.le)
  have houter₃ : 0 ≤ z 7 := le_trans houter₂ hz47
  have h03one : z 3 < 1 := lt_trans h34 (lt_trans h45 (lt_trans h56 (lt_trans h67 h7one)))
  have h47one : z 7 < 1 := h7one
  have houter₁ : 0 ≤ z 3 := le_trans h0.le hz03
  have hsep := hω (z 0) (z 3) (z 4) (z 7) h0 hz03 h34 hz47 h47one
  have hmin_ne :
      continuousRationalIntervalInf (LISPowerLaw.bridgePath W hcont ω)
          (z 0) (z 3) h0.le houter₁ h03one.le hz03 ≠
      continuousRationalIntervalInf (LISPowerLaw.bridgePath W hcont ω)
          (z 4) (z 7) houter₂ houter₃ h47one.le hz47 := by
    have hbridge := hsep
    rw [← bridgePath_continuousRationalIntervalInf_eq hcont ω (z 0) (z 3)
        h0.le houter₁ h03one.le hz03,
      ← bridgePath_continuousRationalIntervalInf_eq hcont ω (z 4) (z 7)
        houter₂ houter₃ h47one.le hz47] at hbridge
    exact hbridge
  apply hmin_ne
  simpa [rationalIntervalInfTotal, h0.le, houter₁, h03one.le, hz03,
    houter₂, houter₃, h47one.le, hz47] using houterEq


/-- Almost surely, distinct interior local minima of a Brownian bridge have different values.
The proof reduces each local minimum to a rational interval contained in its minimizing
neighborhood. -/
theorem ae_brownianBridge_distinct_local_min_values {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ m n : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      0 < (n : ℝ) → (n : ℝ) < 1 →
      IsLocalMin (fun t : I => LISPowerLaw.bridgePath W hcont ω t) m →
      IsLocalMin (fun t : I => LISPowerLaw.bridgePath W hcont ω t) n →
      m ≠ n → LISPowerLaw.bridgePath W hcont ω m ≠ LISPowerLaw.bridgePath W hcont ω n := by
  filter_upwards [ae_brownianBridge_all_rational_interval_minima_distinct hW hcont]
    with ω hω
  have hsep : ∀ p q r s : ℚ, (hp₀ : 0 < p) → (hpq : p ≤ q) → (hqr : q < r) →
      (hrs : r ≤ s) → (hs₁ : s < 1) →
      continuousRationalIntervalInf (LISPowerLaw.bridgePath W hcont ω) p q
          (le_of_lt hp₀) (le_trans (le_of_lt hp₀) hpq)
          (le_trans hqr.le (le_trans hrs hs₁.le)) hpq ≠
        continuousRationalIntervalInf (LISPowerLaw.bridgePath W hcont ω) r s
          (le_trans (le_trans (le_of_lt hp₀) hpq) hqr.le)
          (le_trans (le_trans (le_of_lt hp₀) hpq) (le_trans hqr.le hrs))
          hs₁.le hrs := by
    intro p q r s hp₀ hpq hqr hrs hs₁
    have hq₀ : 0 ≤ q := le_trans (le_of_lt hp₀) hpq
    have hr₀ : 0 ≤ r := le_trans hq₀ hqr.le
    have hs₀ : 0 ≤ s := le_trans hr₀ hrs
    have hq₁ : q ≤ 1 := le_trans hqr.le (le_trans hrs hs₁.le)
    have hbridge := hω p q r s hp₀ hpq hqr hrs hs₁
    rw [← bridgePath_continuousRationalIntervalInf_eq hcont ω p q
      (le_of_lt hp₀) hq₀ hq₁ hpq,
      ← bridgePath_continuousRationalIntervalInf_eq hcont ω r s
        hr₀ hs₀ hs₁.le hrs] at hbridge
    exact hbridge
  intro m n hm₀ hm₁ hn₀ hn₁ hm hn hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact distinct_local_min_values_of_rational_interval_infs
      (LISPowerLaw.bridgePath W hcont ω) hsep hlt hm₀ hn₁ hm hn
  · exact (distinct_local_min_values_of_rational_interval_infs
      (LISPowerLaw.bridgePath W hcont ω) hsep hgt hn₀ hm₁ hn hm).symm

/-- Away from the cyclic seam, a local minimum of a cyclically shifted path pulls back to a local
minimum of the original path. -/
theorem isLocalMin_of_cyclicShift_isLocalMin {f : C(I, ℝ)} {τ t : I}
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hseam : (τ : ℝ) + (t : ℝ) ≠ 1)
    (hmin : IsLocalMin (fun u : I => cyclicShiftUnitInterval f τ u) t) :
    IsLocalMin (fun u : I => f u) (rotateUnitInterval τ t) := by
  change ∀ᶠ u : I in 𝓝 t,
    cyclicShiftUnitInterval f τ t ≤ cyclicShiftUnitInterval f τ u at hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmin
  have hsum₀ : 0 ≤ (τ : ℝ) + (t : ℝ) := add_nonneg τ.2.1 t.2.1
  have hsum₂ : (τ : ℝ) + (t : ℝ) < 2 := by nlinarith [τ.2.2, ht₁]
  have hnotzero : (τ : ℝ) + (t : ℝ) - 1 ≠ 0 := by
    intro h
    apply hseam
    linarith
  let s : I := rotateUnitInterval τ t
  have hs₀ : 0 < (s : ℝ) := by
    rcases lt_or_gt_of_ne hseam with hlt | hgt
    · rw [rotateUnitInterval_eq_of_add_lt hsum₀ hlt]
      linarith [τ.2.1, ht₀]
    · rw [rotateUnitInterval_eq_of_add_gt_one hgt.le hsum₂]
      linarith
  have hs₁ : (s : ℝ) < 1 := by
    rcases lt_or_gt_of_ne hseam with hlt | hgt
    · rw [rotateUnitInterval_eq_of_add_lt hsum₀ hlt]
      exact hlt
    · rw [rotateUnitInterval_eq_of_add_gt_one hgt.le hsum₂]
      linarith
  let δ : ℝ := min (r / 2) (min ((t : ℝ) / 2)
    (min ((1 - (t : ℝ)) / 2)
      (min ((s : ℝ) / 2) (min ((1 - (s : ℝ)) / 2)
        (|((τ : ℝ) + (t : ℝ)) - 1| / 2)))))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδr : δ < r := by
    dsimp [δ]
    have hle : δ ≤ r / 2 := min_le_left _ _
    linarith [hr]
  have hδt : δ < (t : ℝ) := by
    dsimp [δ]
    have hle : δ ≤ (t : ℝ) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [ht₀]
  have hδ1t : δ < 1 - (t : ℝ) := by
    dsimp [δ]
    have hle : δ ≤ (1 - (t : ℝ)) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [ht₁]
  have hδs : δ < (s : ℝ) := by
    dsimp [δ]
    have hle : δ ≤ (s : ℝ) / 2 := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith [hs₀]
  have hδ1s : δ < 1 - (s : ℝ) := by
    dsimp [δ]
    have hle : δ ≤ (1 - (s : ℝ)) / 2 := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))))
    linarith [hs₁]
  have hδseam : δ ≤ |((τ : ℝ) + (t : ℝ)) - 1| / 2 := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hmin' : IsLocalMin (fun u : I => f u) (rotateUnitInterval τ t) := by
    change ∀ᶠ v : I in 𝓝 s, f s ≤ f v
    apply Filter.eventually_iff_exists_mem.mpr
    refine ⟨Metric.ball s δ, Metric.ball_mem_nhds _ hδ, ?_⟩
    intro v hv
    have hvdist : |(v : ℝ) - (rotateUnitInterval τ t : ℝ)| < δ := by
      have hdist : dist v s = dist (v : ℝ) (s : ℝ) := rfl
      rw [Metric.mem_ball, hdist, Real.dist_eq] at hv
      exact hv
    rcases abs_lt.mp hvdist with ⟨hvlow, hvhigh⟩
    have hv₀ : 0 < (v : ℝ) := by linarith [hs₀, hδs, hvlow]
    have hv₁ : (v : ℝ) < 1 := by linarith [hs₁, hδ1s, hvhigh]
    let u : I := ⟨(t : ℝ) + ((v : ℝ) - (rotateUnitInterval τ t : ℝ)),
      ⟨by linarith [hδt], by linarith [hδ1t]⟩⟩
    have hut : u ∈ Metric.ball t r := by
      apply Metric.mem_ball.mpr
      have hdist : dist (u : I) t = dist (u : ℝ) (t : ℝ) := rfl
      rw [hdist, Real.dist_eq]
      have heq : (u : ℝ) - (t : ℝ) = (v : ℝ) - (rotateUnitInterval τ t : ℝ) := by
        dsimp [u]
        ring
      rw [heq]
      exact hvdist.trans hδr
    have hrot : rotateUnitInterval τ u = v := by
      apply Subtype.ext
      rcases lt_or_gt_of_ne hseam with hlt | hgt
      · have htval : (rotateUnitInterval τ t : ℝ) = (τ : ℝ) + (t : ℝ) :=
          rotateUnitInterval_eq_of_add_lt hsum₀ hlt
        have hsumu : (τ : ℝ) + (u : ℝ) = (v : ℝ) := by
          dsimp [u]
          rw [htval]
          ring
        rw [rotateUnitInterval_eq_of_add_lt]
        · exact hsumu
        · rw [hsumu]
          exact hv₀.le
        · rw [hsumu]
          exact hv₁
      · have htval : (rotateUnitInterval τ t : ℝ) = (τ : ℝ) + (t : ℝ) - 1 :=
          rotateUnitInterval_eq_of_add_gt_one hgt.le hsum₂
        have hsumu : (τ : ℝ) + (u : ℝ) = (v : ℝ) + 1 := by
          dsimp [u]
          rw [htval]
          ring
        rw [rotateUnitInterval_eq_of_add_gt_one]
        · change (τ : ℝ) + (u : ℝ) - 1 = (v : ℝ)
          linarith [hsumu]
        · rw [hsumu]
          linarith [hv₀]
        · rw [hsumu]
          linarith [hv₁]
    have hlocal := hball hut
    change f s - f τ ≤ f (rotateUnitInterval τ u) - f τ at hlocal
    rw [hrot] at hlocal
    linarith
  exact hmin'

/-- Cyclic rotation is injective on interior points of the unit interval. -/
theorem rotateUnitInterval_injective_interior {τ x y : I}
    (hx₀ : 0 < (x : ℝ)) (hx₁ : (x : ℝ) < 1)
    (hy₀ : 0 < (y : ℝ)) (hy₁ : (y : ℝ) < 1)
    (hxy : rotateUnitInterval τ x = rotateUnitInterval τ y) : x = y := by
  have hxsum₀ : 0 ≤ (τ : ℝ) + (x : ℝ) := add_nonneg τ.2.1 x.2.1
  have hxsum₂ : (τ : ℝ) + (x : ℝ) < 2 := by nlinarith [τ.2.2, hx₁]
  have hysum₀ : 0 ≤ (τ : ℝ) + (y : ℝ) := add_nonneg τ.2.1 y.2.1
  have hysum₂ : (τ : ℝ) + (y : ℝ) < 2 := by nlinarith [τ.2.2, hy₁]
  have hxfract : (rotateUnitInterval τ x : ℝ) = Int.fract ((τ : ℝ) + (x : ℝ)) := by
    unfold rotateUnitInterval
    exact congrArg Subtype.val (Set.projIcc_of_mem _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hyfract : (rotateUnitInterval τ y : ℝ) = Int.fract ((τ : ℝ) + (y : ℝ)) := by
    unfold rotateUnitInterval
    exact congrArg Subtype.val (Set.projIcc_of_mem _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hfract : Int.fract ((τ : ℝ) + (x : ℝ)) = Int.fract ((τ : ℝ) + (y : ℝ)) := by
    calc
      Int.fract ((τ : ℝ) + (x : ℝ)) = (rotateUnitInterval τ x : ℝ) := hxfract.symm
      _ = (rotateUnitInterval τ y : ℝ) := congrArg Subtype.val hxy
      _ = Int.fract ((τ : ℝ) + (y : ℝ)) := hyfract
  obtain ⟨z, hz⟩ := (Int.fract_eq_fract).mp hfract
  have hzloR : (-1 : ℝ) < (z : ℝ) := by rw [← hz]; linarith [hx₀, hx₁, hy₀, hy₁]
  have hzhiR : (z : ℝ) < 1 := by rw [← hz]; linarith [hx₀, hx₁, hy₀, hy₁]
  have hzlo : (-1 : ℤ) < z := by exact_mod_cast hzloR
  have hzhi : z < 1 := by exact_mod_cast hzhiR
  have hz0 : z = 0 := by omega
  have hxyR : (x : ℝ) = y := by
    rw [hz0] at hz
    have hzR : (τ : ℝ) + (x : ℝ) - ((τ : ℝ) + (y : ℝ)) = 0 := by
      exact_mod_cast hz
    linarith [hzR]
  exact Subtype.ext hxyR

/-- Rotation sends an interior point to an interior point unless it is exactly at the seam. -/
theorem rotateUnitInterval_mem_Ioo_of_ne_seam {τ t : I}
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hseam : (τ : ℝ) + (t : ℝ) ≠ 1) :
    0 < (rotateUnitInterval τ t : ℝ) ∧ (rotateUnitInterval τ t : ℝ) < 1 := by
  have hsum₀ : 0 ≤ (τ : ℝ) + (t : ℝ) := add_nonneg τ.2.1 t.2.1
  have hsum₂ : (τ : ℝ) + (t : ℝ) < 2 := by nlinarith [τ.2.2, ht₁]
  rcases lt_or_gt_of_ne hseam with hlt | hgt
  · rw [rotateUnitInterval_eq_of_add_lt hsum₀ hlt]
    constructor <;> linarith [τ.2.1, ht₀]
  · rw [rotateUnitInterval_eq_of_add_gt_one hgt.le hsum₂]
    constructor <;> linarith

/-- At the cyclic seam, a local minimum of the shifted path would give a one-sided local minimum
of the original path at time zero. -/
theorem isLocalMin_zero_of_cyclicShift_isLocalMin_at_seam {f : C(I, ℝ)} {τ t : I}
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hseam : (τ : ℝ) + (t : ℝ) = 1)
    (hmin : IsLocalMin (fun u : I => cyclicShiftUnitInterval f τ u) t) :
    IsLocalMin (fun u : I => f u) 0 := by
  change ∀ᶠ u : I in 𝓝 t,
    cyclicShiftUnitInterval f τ t ≤ cyclicShiftUnitInterval f τ u at hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmin
  let ε : ℝ := min (r / 2) (min ((1 - (t : ℝ)) / 2) (1 / 2))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε < r := by
    dsimp [ε]
    have hle : ε ≤ r / 2 := min_le_left _ _
    linarith [hr]
  have hεt : ε < 1 - (t : ℝ) := by
    dsimp [ε]
    have hle : ε ≤ (1 - (t : ℝ)) / 2 := min_le_right _ _ |>.trans (min_le_left _ _)
    linarith [ht₁]
  have hmin0 : IsLocalMin (fun u : I => f u) 0 := by
    change ∀ᶠ v : I in 𝓝 0, f 0 ≤ f v
    apply Filter.eventually_iff_exists_mem.mpr
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, ?_⟩
    intro v hv
    have hvdist : |(v : ℝ)| < ε := by
      have hdist : dist v (0 : I) = dist (v : ℝ) 0 := rfl
      rw [Metric.mem_ball, hdist, Real.dist_eq] at hv
      simpa using hv
    have hv₀ : 0 ≤ (v : ℝ) := v.2.1
    have hv₁ : (v : ℝ) < ε := (abs_lt.mp hvdist).2
    have hεone : ε < 1 := by
      dsimp [ε]
      have hle : ε ≤ (1 : ℝ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    let u : I := ⟨(t : ℝ) + (v : ℝ), ⟨by linarith [ht₀, hv₀], by linarith [hεt, hv₁]⟩⟩
    have hut : u ∈ Metric.ball t r := by
      apply Metric.mem_ball.mpr
      have hdist : dist (u : I) t = dist (u : ℝ) (t : ℝ) := rfl
      rw [hdist, Real.dist_eq]
      have heq : (u : ℝ) - (t : ℝ) = (v : ℝ) := by dsimp [u]; ring
      rw [heq, abs_of_nonneg hv₀]
      exact hv₁.trans hεr
    have hrot : rotateUnitInterval τ u = v := by
      apply Subtype.ext
      have hsumu : (τ : ℝ) + (u : ℝ) = 1 + (v : ℝ) := by
        dsimp [u]
        rw [← hseam]
        ring
      rw [rotateUnitInterval_eq_of_add_gt_one]
      · change (τ : ℝ) + (u : ℝ) - 1 = (v : ℝ)
        linarith [hsumu]
      · rw [hsumu]
        linarith [hv₀]
      · rw [hsumu]
        have hvltone : (v : ℝ) < 1 := hv₁.trans hεone
        linarith [hvltone]
    have hlocal := hball hut
    have hrot₀ : rotateUnitInterval τ t = 0 := by
      apply Subtype.ext
      unfold rotateUnitInterval
      rw [hseam]
      simp
    change f (rotateUnitInterval τ t) - f τ ≤ f (rotateUnitInterval τ u) - f τ at hlocal
    rw [hrot₀, hrot] at hlocal
    linarith
  exact hmin0

/-- Almost every Vervaat transform of a Brownian bridge has strict interior local minima with
pairwise distinct values. The rational interval event transfers through rotation; the seam is
excluded by the one-sided bridge drop at zero. -/
theorem ae_vervaat_brownianBridge_hasStrictDistinctInteriorLocalMinima {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∃ hV : Continuous (LISPowerLaw.vervaat
        (LISPowerLaw.bridgePath W hcont ω)),
      HasStrictDistinctInteriorLocalMinima
        ⟨LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω), hV⟩ := by
  filter_upwards [ae_brownianBridge_distinct_local_min_values hW hcont,
    ae_brownianBridge_zero_not_localMin hW hcont,
    ae_bridgePath_endpoints_eq hW hcont] with ω hdistinct hseam hend
  let f : C(I, ℝ) := LISPowerLaw.bridgePath W hcont ω
  let τ : I := LISPowerLaw.firstArgmin f
  let V : C(I, ℝ) := ⟨LISPowerLaw.vervaat f,
    LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  have hV : (V : I → ℝ) =
      fun t => cyclicShiftUnitInterval f τ t := by
    funext t
    dsimp [V, LISPowerLaw.vervaat, cyclicShiftUnitInterval, rotateUnitInterval, τ]
  have hvalues : ∀ m n : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      0 < (n : ℝ) → (n : ℝ) < 1 →
      IsLocalMin (fun t : I => V t) m →
      IsLocalMin (fun t : I => V t) n →
      m ≠ n → V m ≠ V n := by
    intro m n hm₀ hm₁ hn₀ hn₁ hm hn hmn
    have hmshift : IsLocalMin (fun t : I => cyclicShiftUnitInterval f τ t) m := by
      simpa only [hV] using hm
    have hnshift : IsLocalMin (fun t : I => cyclicShiftUnitInterval f τ t) n := by
      simpa only [hV] using hn
    have hmseam : (τ : ℝ) + (m : ℝ) ≠ 1 := by
      intro h
      exact hseam (isLocalMin_zero_of_cyclicShift_isLocalMin_at_seam hm₀ hm₁ h hmshift)
    have hnseam : (τ : ℝ) + (n : ℝ) ≠ 1 := by
      intro h
      exact hseam (isLocalMin_zero_of_cyclicShift_isLocalMin_at_seam hn₀ hn₁ h hnshift)
    let sm : I := rotateUnitInterval τ m
    let sn : I := rotateUnitInterval τ n
    have hmlocal : IsLocalMin (fun t : I => f t) sm :=
      isLocalMin_of_cyclicShift_isLocalMin hm₀ hm₁ hmseam hmshift
    have hnlocal : IsLocalMin (fun t : I => f t) sn :=
      isLocalMin_of_cyclicShift_isLocalMin hn₀ hn₁ hnseam hnshift
    have hsm_interior := rotateUnitInterval_mem_Ioo_of_ne_seam hm₀ hm₁ hmseam
    have hsn_interior := rotateUnitInterval_mem_Ioo_of_ne_seam hn₀ hn₁ hnseam
    have hsmne : sm ≠ sn := by
      intro heq
      have hmn' := rotateUnitInterval_injective_interior hm₀ hm₁ hn₀ hn₁ heq
      exact hmn hmn'
    have hbridge : f sm ≠ f sn :=
      hdistinct sm sn hsm_interior.1 hsm_interior.2 hsn_interior.1 hsn_interior.2
        hmlocal hnlocal hsmne
    intro hval
    apply hbridge
    have hval' : f sm - f τ = f sn - f τ := by
      have hshiftval : cyclicShiftUnitInterval f τ m = cyclicShiftUnitInterval f τ n := by
        simpa only [hV] using hval
      simpa [cyclicShiftUnitInterval, sm, sn] using hshiftval
    linarith [hval']
  exact ⟨LISPowerLaw.Brownian.continuous_vervaat f hend,
    hasStrictDistinctInteriorLocalMinima_of_distinctValues V hvalues⟩

/-- A measurable continuous-path version of the Vervaat bridge almost surely avoids the
countable rational tie event. This is the event-level form used for transfer by the excursion law. -/
theorem exists_measurable_vervaatVersion_not_hasRationalMinTie {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    (hVraw : AEMeasurable
      (fun ω => (LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω) : I → ℝ)) P) :
    ∃ v : Ω → C(I, ℝ), Measurable v ∧
      (∀ᵐ ω ∂P, (v ω : I → ℝ) =
        (LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω) : I → ℝ)) ∧
      ∀ᵐ ω ∂P, ¬ HasRationalMinTie (v ω) := by
  have hVcont : ∀ᵐ ω ∂P,
      Continuous (LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω)) :=
    ae_continuous_vervaat_bridge hW hcont
  obtain ⟨v, hv, hvEq⟩ := exists_measurable_continuous_path_version hVraw hVcont
  refine ⟨v, hv, hvEq, ?_⟩
  filter_upwards [ae_vervaat_brownianBridge_hasStrictDistinctInteriorLocalMinima hW hcont,
    hvEq] with ω hprops hrawEq
  obtain ⟨hV, hstrict⟩ := hprops
  have hpath : v ω =
      (⟨LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω), hV⟩ : C(I, ℝ)) := by
    apply ContinuousMap.ext
    intro t
    exact congrFun hrawEq t
  have hstrict' : HasStrictDistinctInteriorLocalMinima (v ω) := by
    simpa only [hpath] using hstrict
  intro htie
  exact hasRationalMinTie_not_hasStrictDistinctInteriorLocalMinima (v ω) htie hstrict'

/-- The defining Vervaat-law identity transfers avoidance of rational local-minimum ties to a
Brownian excursion. -/
theorem ae_brownianExcursion_not_hasRationalMinTie {Ω : Type*}
    [MeasurableSpace Ω] {e : Ω → C(I, ℝ)} {P : Measure Ω}
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (h : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ¬ HasRationalMinTie (e ω) := by
  rcases h with ⟨Ω', mΩ', P', W, hcont, hP, hP', hW, he_raw, hv_raw, hlaw⟩
  let V : Ω' → I → ℝ := fun ω =>
    LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω)
  obtain ⟨v, hv, hvEq, hVnoTie⟩ :=
    exists_measurable_vervaatVersion_not_hasRationalMinTie hW hcont hv_raw
  have heC : Measurable e := measurable_continuous_sample he_meas
  have hrawlaw : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω => (v ω : I → ℝ)) := by
    calc
      P.map (fun ω => (e ω : I → ℝ)) = P'.map V := hlaw
      _ = P'.map (fun ω => (v ω : I → ℝ)) :=
        Measure.map_congr (Filter.EventuallyEq.symm hvEq)
  have heqLaw := @map_eq_of_raw_path_map_eq Ω Ω' inferInstance mΩ' P P' hP hP'
    e v heC.aemeasurable hv.aemeasurable hrawlaw
  let A : Set C(I, ℝ) := {f | HasRationalMinTie f}
  have hA : MeasurableSet A := by
    simpa [A] using measurableSet_hasRationalMinTie
  have hzero : P' {ω | v ω ∈ A} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hVnoTie] with ω hω
    simpa [A] using hω
  have htrans := ae_not_mem_of_map_eq_of_measure_zero
    heC.aemeasurable hv.aemeasurable heqLaw hA hzero
  filter_upwards [htrans] with ω hω
  simpa [A] using hω

/-- Almost surely, an excursion has strict interior local minima with distinct values. -/
theorem ae_localMin_strict_distinct {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {P : Measure Ω}
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (h : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, HasStrictDistinctInteriorLocalMinima (e ω) := by
  filter_upwards [ae_brownianExcursion_not_hasRationalMinTie he_meas h] with ω hω
  exact hasStrictDistinctInteriorLocalMinima_of_not_hasRationalMinTie (e ω) hω

/-- Almost surely, every interval with regular endpoints has a unique strict interior minimizer. -/
theorem ae_uniqueMin_of_isBrownianExcursion {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {P : Measure Ω}
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (h : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧
        ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → e ω m < e ω u := by
  exact ae_uniqueMin_of_ae_path_properties
    (ae_volume_not_isRegularPoint he_meas h)
    (ae_localMin_strict_distinct he_meas h)


end LISPowerLaw.Proofs.Regularity

end
