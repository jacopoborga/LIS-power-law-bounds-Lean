module

public import Mathlib
public import LISPowerLaw.Frozen.D98_cellSignRelation
public import LISPowerLaw.Frozen.D81_subExcursion
public import LISPowerLaw.Proofs.Setup.W3Perm.Conc1

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A parent local minimum can receive at most one sign from its least rational-interval index. -/
theorem minSign_sign_unique {f : I → ℝ} {s : ℕ → Sign} {m : I}
    {sg sg' : Sign} (h : MinSign f s m sg) (h' : MinSign f s m sg') : sg = sg' := by
  rcases h with ⟨j, hj, hleast, hsign⟩
  rcases h' with ⟨j', hj', hleast', hsign'⟩
  have hidx : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact False.elim (hleast' j hlt hj)
    · exact heq
    · exact False.elim (hleast j' hgt hj')
  subst j'
  rw [hsign] at hsign'
  exact hsign'

/-- The sign recorded by `cellSignRelation` is unique, even when the parent cell is represented
by different tags. -/
theorem cellSignRelation_sign_unique (f : C(I, ℝ)) (s : ℕ → Sign)
    (a c : I) (hac : a < c) (h : ℝ) (j : ℕ) {sg sg' : Sign}
    (hsg : cellSignRelation f s a c hac h j sg)
    (hsg' : cellSignRelation f s a c hac h j sg') : sg = sg' := by
  rcases hsg with ⟨u, m, hu, hmin, hm, hsign⟩
  rcases hsg' with ⟨u', m', hu', hmin', hm', hsign'⟩
  have huEq : u = u' := by
    by_contra hne
    have hlt : (subExcursion f a c hac h) u < (subExcursion f a c hac h) u' :=
      hmin.2.2 u' (le_of_lt hmin'.1) (le_of_lt hmin'.2.1) (Ne.symm hne)
    have hgt : (subExcursion f a c hac h) u' < (subExcursion f a c hac h) u :=
      hmin'.2.2 u (le_of_lt hmin.1) (le_of_lt hmin.2.1) hne
    linarith
  have hmEq : m = m' := by
    apply Subtype.ext
    rw [hm, hm', huEq]
  subst m'
  exact minSign_sign_unique hsign hsign'

/-- Choose a full sign sequence from a partial sign relation, preserving every sign that the
relation actually records. Coordinates outside its domain receive the default minus sign. -/
noncomputable def canonicalCellSignSequence (R : ℕ → Sign → Prop) : ℕ → Sign :=
  by
    classical
    exact fun j => if R j Sign.plus then Sign.plus else Sign.minus

/-- The canonical full sign sequence depends measurably on the partial sign relation. -/
theorem measurable_canonicalCellSignSequence :
    Measurable (canonicalCellSignSequence :
      (ℕ → Sign → Prop) → ℕ → Sign) := by
  classical
  apply measurable_pi_iff.mpr
  intro j
  have hEval : Measurable fun R : ℕ → Sign → Prop => R j Sign.plus := by
    exact (measurable_pi_apply Sign.plus).comp
      (measurable_pi_apply j : Measurable fun R : ℕ → Sign → Prop => R j)
  have hSet : MeasurableSet {R : ℕ → Sign → Prop | R j Sign.plus} :=
    measurableSet_setOfPred.mpr hEval
  change Measurable fun R : ℕ → Sign → Prop =>
    if R j Sign.plus then Sign.plus else Sign.minus
  exact Measurable.ite hSet measurable_const measurable_const

theorem canonicalCellSignSequence_spec (R : ℕ → Sign → Prop)
    (hunique : ∀ j sg sg', R j sg → R j sg' → sg = sg') :
    ∀ j sg, R j sg → canonicalCellSignSequence R j = sg := by
  classical
  intro j sg hsg
  cases sg with
  | plus => simp [canonicalCellSignSequence, hsg]
  | minus =>
    by_cases hp : R j Sign.plus
    · have heq := hunique j Sign.plus Sign.minus hp hsg
      cases heq
    · simp [canonicalCellSignSequence, hp]

theorem cellSignRelation_canonicalSequence_spec (f : C(I, ℝ)) (s : ℕ → Sign)
    (a c : I) (hac : a < c) (h : ℝ) :
    ∀ j sg, cellSignRelation f s a c hac h j sg →
      canonicalCellSignSequence (cellSignRelation f s a c hac h) j = sg := by
  exact canonicalCellSignSequence_spec _
    (fun j sg sg' => cellSignRelation_sign_unique f s a c hac h j)

/-- Vertical rescaling in `subExcursion` preserves strict height comparisons at the corresponding
affine points of the parent interval. -/
theorem subExcursion_height_lt_iff {f : I → ℝ} (a c : I) (hac : a < c) (h : ℝ)
    (u v : I) :
    subExcursion f a c hac h u < subExcursion f a c hac h v ↔
      f ⟨(1 - (u : ℝ)) * a + u * c, by
        have := a.2.1; have := c.2.1; have := u.2.1; have := u.2.2
        have := a.2.2; have := c.2.2
        constructor <;> nlinarith⟩ <
        f ⟨(1 - (v : ℝ)) * a + v * c, by
          have := a.2.1; have := c.2.1; have := v.2.1; have := v.2.2
          have := a.2.2; have := c.2.2
          constructor <;> nlinarith⟩ := by
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  have hscale : 0 < Real.sqrt ((c : ℝ) - a) := Real.sqrt_pos.2 (sub_pos.mpr hac')
  change ((f ⟨(1 - (u : ℝ)) * a + u * c, by
      have := a.2.1; have := c.2.1; have := u.2.1; have := u.2.2
      have := a.2.2; have := c.2.2
      constructor <;> nlinarith⟩ - h) / Real.sqrt ((c : ℝ) - a)) <
    ((f ⟨(1 - (v : ℝ)) * a + v * c, by
      have := a.2.1; have := c.2.1; have := v.2.1; have := v.2.2
      have := a.2.2; have := c.2.2
      constructor <;> nlinarith⟩ - h) / Real.sqrt ((c : ℝ) - a)) ↔ _
  rw [div_lt_div_iff_of_pos_right hscale]
  exact sub_lt_sub_iff_right h

/-- The affine coordinate map from a child interval into its parent interval is strictly
increasing. This preserves the horizontal order of the sample tags when a child LIS is read in
parent coordinates. -/
noncomputable def cellAffinePoint (a c : I) (u : I) : I :=
  ⟨(1 - (u : ℝ)) * a + u * c, by
    have := a.2.1; have := c.2.1; have := u.2.1; have := u.2.2
    have := a.2.2; have := c.2.2
    constructor <;> nlinarith⟩

theorem cellAffinePoint_strictMono (a c : I) (hac : a < c) :
    StrictMono (cellAffinePoint a c) := by
  intro u v huv
  change (1 - (u : ℝ)) * a + u * c < (1 - (v : ℝ)) * a + v * c
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  have huv' : (u : ℝ) < v := by exact_mod_cast huv
  nlinarith

/-- The path defining a rescaled child excursion is continuous whenever the parent path is.
-/
theorem continuous_subExcursion_of_continuous {f : I → ℝ} (hf : Continuous f)
    (a c : I) (hac : a < c) (h : ℝ) :
    Continuous (subExcursion f a c hac h) := by
  have hmap : Continuous (cellAffinePoint a c) := by
    apply Continuous.subtype_mk
    change Continuous (fun u : I => (1 - (u : ℝ)) * a + u * c)
    fun_prop
  unfold subExcursion
  have hpath : Continuous fun u : I => f (cellAffinePoint a c u) := hf.comp hmap
  exact (hpath.sub continuous_const).div_const (Real.sqrt ((c : ℝ) - a))

/-- The affine child coordinate covers the whole closed parent interval. -/
theorem cellAffinePoint_surjectiveOn_Icc {a c x : I} (hac : a < c)
    (hax : a ≤ x) (hxc : x ≤ c) :
    ∃ u : I, cellAffinePoint a c u = x := by
  have hac' : (a : ℝ) < c := by exact_mod_cast hac
  have hax' : (a : ℝ) ≤ x := by exact_mod_cast hax
  have hxc' : (x : ℝ) ≤ c := by exact_mod_cast hxc
  have hden : 0 < (c : ℝ) - a := sub_pos.mpr hac'
  let u : I := ⟨((x : ℝ) - a) / ((c : ℝ) - a),
    ⟨div_nonneg (sub_nonneg.mpr hax') hden.le,
      (div_le_one hden).2 (sub_le_sub_right hxc' a)⟩⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change (1 - (u : ℝ)) * a + u * c = x
  dsimp [u]
  field_simp
  ring

/-- For two child sample locations, strict vertical order after rescaling is exactly strict
vertical order at their corresponding parent locations. -/
theorem cellAffinePoint_height_lt_iff {f : I → ℝ} (a c : I) (hac : a < c) (h : ℝ)
    (u v : I) :
    subExcursion f a c hac h u < subExcursion f a c hac h v ↔
      f (cellAffinePoint a c u) < f (cellAffinePoint a c v) := by
  exact subExcursion_height_lt_iff a c hac h u v

/-- A strict child minimum on a closed subinterval is a strict parent minimum on the
corresponding affine image interval. -/
theorem isMinPt_subExcursion_parent {f : C(I, ℝ)}
    (a c : I) (hac : a < c) (h : ℝ) {x y u : I}
    (_hxy : x < y) (hxu : x < u) (huy : u < y)
    (hmin : ∀ v : I, x ≤ v → v ≤ y → v ≠ u →
      subExcursion f a c hac h u < subExcursion f a c hac h v) :
    LISPowerLaw.Setup.W3Perm.IsMinPt (f : I → ℝ)
      (cellAffinePoint a c x) (cellAffinePoint a c y) (cellAffinePoint a c u) := by
  let P := cellAffinePoint a c
  have hmono := cellAffinePoint_strictMono a c hac
  have hax : a ≤ P x := by
    change (a : ℝ) ≤ (1 - (x : ℝ)) * a + x * c
    have ha := a.2.1
    have hx := x.2.1
    have hxac : (a : ℝ) < c := by exact_mod_cast hac
    nlinarith
  have hyc : P y ≤ c := by
    change (1 - (y : ℝ)) * a + y * c ≤ (c : ℝ)
    have hc := c.2.2
    have hy := y.2.2
    have hxac : (a : ℝ) < c := by exact_mod_cast hac
    nlinarith
  refine ⟨hmono hxu, hmono huy, ?_⟩
  intro z hzx hzy hzne
  have haz : a ≤ z := le_trans hax hzx
  have hzc : z ≤ c := le_trans hzy hyc
  obtain ⟨v, hv⟩ := cellAffinePoint_surjectiveOn_Icc hac haz hzc
  have hxv : x ≤ v := by
    by_contra hnot
    have hvx : v < x := lt_of_not_ge hnot
    have hlt := hmono hvx
    rw [hv] at hlt
    exact (not_lt_of_ge hzx hlt).elim
  have hvy : v ≤ y := by
    by_contra hnot
    have hyv : y < v := lt_of_not_ge hnot
    have hlt := hmono hyv
    rw [hv] at hlt
    exact (not_lt_of_ge hzy hlt).elim
  have hvne : v ≠ u := by
    intro heq
    apply hzne
    rw [← hv, heq]
  have hheight := cellAffinePoint_height_lt_iff (f := f) a c hac h u v
  rw [← hv]
  exact hheight.mp (hmin v hxv hvy hvne)

/-- With the canonical sign sequence reconstructed from `cellSignRelation`, a child `MinBetween`
witness transports to the parent `MinBetween` relation. The child and parent minimum signs are
forced to agree by their common least rational interval witness. -/
theorem minBetween_subExcursion_parent_canonical {f : C(I, ℝ)} {s : ℕ → Sign}
    (a c : I) (hac : a < c) (h : ℝ) {x y : I} {sg : Sign}
    (hchild : MinBetween (subExcursion f a c hac h)
      (canonicalCellSignSequence (cellSignRelation f s a c hac h)) x y sg) :
    MinBetween (f : I → ℝ) s (cellAffinePoint a c x) (cellAffinePoint a c y) sg := by
  rcases hchild with ⟨hxy, u, hxu, huy, hmin, hchildSign⟩
  rcases hchildSign with ⟨j, hunique, hleast, hchildValue⟩
  have hparentMin := isMinPt_subExcursion_parent a c hac h hxy hxu huy hmin
  obtain ⟨sgParent, hparentSign⟩ :=
    LISPowerLaw.Setup.W3Perm.exists_minSign (f : I → ℝ) s hparentMin
  have hu0 : (0 : I) < u := lt_of_le_of_lt x.property.1 hxu
  have hu1 : u < (1 : I) := lt_of_lt_of_le huy y.property.2
  have hrelation : cellSignRelation f s a c hac h j sgParent :=
    ⟨u, cellAffinePoint a c u, ⟨hu0, hu1⟩, hunique, rfl, hparentSign⟩
  have hparentValue :=
    cellSignRelation_canonicalSequence_spec f s a c hac h j sgParent hrelation
  have hsame : sgParent = sg := by
    rw [hchildValue] at hparentValue
    exact hparentValue.symm
  have hsign : MinSign (f : I → ℝ) s (cellAffinePoint a c u) sg := by
    rw [← hsame]
    exact hparentSign
  refine ⟨cellAffinePoint_strictMono a c hac hxy, cellAffinePoint a c u,
    cellAffinePoint_strictMono a c hac hxu, cellAffinePoint_strictMono a c hac huy,
    ?_, hsign⟩
  intro z hzx hzy hzne
  exact (isMinPt_subExcursion_parent a c hac h hxy hxu huy hmin).2.2 z hzx hzy hzne
/-- The full child precedence relation transports to the parent path once the child signs are
reconstructed from `cellSignRelation`. -/
theorem excPrec_subExcursion_parent_canonical {f : C(I, ℝ)} {s : ℕ → Sign}
    (a c : I) (hac : a < c) (h : ℝ) {x y : I}
    (hprec : ExcPrec (subExcursion f a c hac h)
      (canonicalCellSignSequence (cellSignRelation f s a c hac h)) x y) :
    ExcPrec (f : I → ℝ) s (cellAffinePoint a c x) (cellAffinePoint a c y) := by
  rcases hprec with hplus | hminus
  · exact Or.inl (minBetween_subExcursion_parent_canonical a c hac h hplus)
  · exact Or.inr (minBetween_subExcursion_parent_canonical a c hac h hminus)

/-- A strict parent minimum between two points of a cell pulls back to the corresponding
rescaled child minimum, with its sign recovered from `cellSignRelation`. -/
theorem minBetween_parent_subExcursion_canonical {f : C(I, ℝ)} {s : ℕ → Sign}
    (a c : I) (hac : a < c) (h : ℝ) {x y : I} {sg : Sign}
    (hparent : MinBetween (f : I → ℝ) s
      (cellAffinePoint a c x) (cellAffinePoint a c y) sg) :
    MinBetween (subExcursion f a c hac h)
      (canonicalCellSignSequence (cellSignRelation f s a c hac h)) x y sg := by
  rcases hparent with ⟨hxyParent, m, hxm, hmy, hminParent, hparentSign⟩
  let P := cellAffinePoint a c
  have hmono := cellAffinePoint_strictMono a c hac
  have hax : a ≤ P x := by
    change (a : ℝ) ≤ (1 - (x : ℝ)) * a + x * c
    have ha := a.2.1
    have hx := x.2.1
    have hac' : (a : ℝ) < c := by exact_mod_cast hac
    nlinarith
  have hyc : P y ≤ c := by
    change (1 - (y : ℝ)) * a + y * c ≤ (c : ℝ)
    have hc := c.2.2
    have hy := y.2.2
    have hac' : (a : ℝ) < c := by exact_mod_cast hac
    nlinarith
  have hxuy : x < y := by
    by_contra hnot
    have hyx : y ≤ x := le_of_not_gt hnot
    exact (not_le_of_gt hxyParent) (hmono.monotone hyx)
  obtain ⟨u, huP⟩ := cellAffinePoint_surjectiveOn_Icc hac
    (hax.trans hxm.le) (hmy.le.trans hyc)
  have hxu : x < u := by
    by_contra hnot
    have hux : u ≤ x := le_of_not_gt hnot
    have hPuPx := hmono.monotone hux
    rw [huP] at hPuPx
    exact (not_le_of_gt hxm) hPuPx
  have huy : u < y := by
    by_contra hnot
    have hyu : y ≤ u := le_of_not_gt hnot
    have hPyPu := hmono.monotone hyu
    rw [huP] at hPyPu
    exact (not_le_of_gt hmy) hPyPu
  have hminChild : ∀ v : I, x ≤ v → v ≤ y → v ≠ u →
      subExcursion f a c hac h u < subExcursion f a c hac h v := by
    intro v hxv hvy hvne
    have hPxPv : P x ≤ P v := hmono.monotone hxv
    have hPvPy : P v ≤ P y := hmono.monotone hvy
    have hvne' : P v ≠ P u := by
      intro heq
      have heq' : cellAffinePoint a c v = cellAffinePoint a c u := by
        simpa [P] using heq
      apply hvne
      exact hmono.injective heq'
    have hvneM : P v ≠ m := by
      rw [← huP]
      exact hvne'
    have hparentlt := hminParent (P v) hPxPv hPvPy hvneM
    have hheight := cellAffinePoint_height_lt_iff (f := f) a c hac h u v
    rw [← huP] at hparentlt
    exact hheight.mpr hparentlt
  have hchildMin : LISPowerLaw.Setup.W3Perm.IsMinPt
      (subExcursion f a c hac h) x y u := ⟨hxu, huy, hminChild⟩
  obtain ⟨sgChild, hchildSign⟩ :=
    LISPowerLaw.Setup.W3Perm.exists_minSign (subExcursion f a c hac h)
      (canonicalCellSignSequence (cellSignRelation f s a c hac h)) hchildMin
  rcases hchildSign with ⟨j, hjUnique, hjLeast, hjValue⟩
  have hu0 : (0 : I) < u := lt_of_le_of_lt x.property.1 hxu
  have hu1 : u < (1 : I) := lt_of_lt_of_le huy y.property.2
  have hrel : cellSignRelation f s a c hac h j sg := by
    refine ⟨u, P u, ⟨hu0, hu1⟩, hjUnique, ?_, ?_⟩
    · rfl
    · have hsign := hparentSign
      rw [← huP] at hsign
      exact hsign
  have hcanonical := cellSignRelation_canonicalSequence_spec f s a c hac h j sg hrel
  have hsg : sgChild = sg := by
    calc
      sgChild = canonicalCellSignSequence (cellSignRelation f s a c hac h) j := hjValue.symm
      _ = sg := hcanonical
  have hchildSign' : MinSign (subExcursion f a c hac h)
      (canonicalCellSignSequence (cellSignRelation f s a c hac h)) u sg := by
    have hsign : canonicalCellSignSequence (cellSignRelation f s a c hac h) j = sg :=
      hjValue.trans hsg
    exact ⟨j, hjUnique, hjLeast, hsign⟩
  exact ⟨hxuy, u, hxu, huy, hminChild, hchildSign'⟩

/-- Within a cell, the child precedence order and its parent precedence order agree once the
child signs are reconstructed from `cellSignRelation`. -/
theorem excPrec_subExcursion_iff_parent_canonical {f : C(I, ℝ)} {s : ℕ → Sign}
    (a c : I) (hac : a < c) (h : ℝ) {x y : I} :
    (ExcPrec (subExcursion f a c hac h)
        (canonicalCellSignSequence (cellSignRelation f s a c hac h)) x y ↔
      ExcPrec (f : I → ℝ) s (cellAffinePoint a c x) (cellAffinePoint a c y)) := by
  constructor
  · exact excPrec_subExcursion_parent_canonical a c hac h
  · intro hparent
    rcases hparent with hplus | hminus
    · exact Or.inl (minBetween_parent_subExcursion_canonical a c hac h hplus)
    · exact Or.inr (minBetween_parent_subExcursion_canonical a c hac h hminus)

end LISPowerLaw.Proofs.ChildLaw

end
