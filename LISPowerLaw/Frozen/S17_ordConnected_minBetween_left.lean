module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec

/-! Frozen support `LISPowerLaw.ordConnected_minBetween_left` ... (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

lemma ordConnected_minBetween_left (f : I → ℝ) (a : ℝ) (m : I) :
    Set.OrdConnected {x : I | (x : ℝ) < a ∧ ∀ u : I, x ≤ u → (u : ℝ) ≤ a → f m < f u} := by
  refine ⟨fun x₁ h₁ x₃ h₃ z hz => ?_⟩
  refine ⟨lt_of_le_of_lt (Subtype.coe_le_coe.mpr hz.2) h₃.1, fun u hzu hua => ?_⟩
  exact h₁.2 u (hz.1.trans hzu) hua

lemma ordConnected_minBetween_right (f : I → ℝ) (b : ℝ) (m : I) :
    Set.OrdConnected {y : I | b < (y : ℝ) ∧ ∀ u : I, b ≤ (u : ℝ) → u ≤ y → f m < f u} := by
  refine ⟨fun y₁ h₁ y₃ h₃ z hz => ?_⟩
  refine ⟨lt_of_lt_of_le h₁.1 (Subtype.coe_le_coe.mpr hz.1), fun u hbu huz => ?_⟩
  exact h₃.2 u hbu (huz.trans hz.2)

lemma minBetween_eq_iUnion (f : I → ℝ) (s : ℕ → Sign) (sg : Sign) :
    {q : I × I | MinBetween f s q.1 q.2 sg} = ⋃ j : ℕ, {q : I × I | ∃ m : I,
      IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧ MinSign f s m sg ∧
      ((q.1 : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.1 ≤ u → (u : ℝ) ≤ (ratInterval j).1 →
        f m < f u) ∧
      ((ratInterval j).2 < (q.2 : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) → u ≤ q.2 →
        f m < f u)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hxy, m, hxm, hmy, hstrict, hms⟩
    have hxm' : (x : ℝ) < m := Subtype.coe_lt_coe.mpr hxm
    have hmy' : (m : ℝ) < y := Subtype.coe_lt_coe.mpr hmy
    obtain ⟨a, hxa, ham⟩ := exists_rat_btwn hxm'
    obtain ⟨b, hmb, hby⟩ := exists_rat_btwn hmy'
    obtain ⟨j, hr⟩ : ∃ j, ratInterval j = (a, b) :=
      ⟨(Denumerable.eqv (ℚ × ℚ)) (a, b), by
        unfold ratInterval
        exact Denumerable.ofNat_encode (α := ℚ × ℚ) (a, b)⟩
    refine ⟨j, m, ?_⟩
    rw [hr]
    refine ⟨⟨ham, hmb, fun u hau hub hne => hstrict u ?_ ?_ hne⟩, hms, ⟨hxa, fun u hxu hua => ?_⟩,
      ⟨hby, fun u hbu huy => ?_⟩⟩
    · exact Subtype.coe_le_coe.mp (hxa.le.trans hau)
    · exact Subtype.coe_le_coe.mp (hub.trans hby.le)
    · refine hstrict u hxu (Subtype.coe_le_coe.mp ?_) ?_
      · linarith
      · intro h
        subst h
        linarith
    · refine hstrict u (Subtype.coe_le_coe.mp ?_) huy ?_
      · linarith
      · intro h
        subst h
        linarith
  · rintro ⟨j, m, hU, hms, ⟨hxa, hx⟩, ⟨hby, hy⟩⟩
    have hxm : (x : ℝ) < m := hxa.trans hU.1
    have hmy : (m : ℝ) < y := hU.2.1.trans hby
    refine ⟨Subtype.coe_lt_coe.mp (hxm.trans hmy), m, Subtype.coe_lt_coe.mp hxm,
      Subtype.coe_lt_coe.mp hmy, fun u hxu huy hne => ?_, hms⟩
    rcases le_total (u : ℝ) (ratInterval j).1 with h1 | h1
    · exact hx u hxu h1
    · rcases le_total (u : ℝ) (ratInterval j).2 with h2 | h2
      · exact hU.2.2 u h1 h2 hne
      · exact hy u h2 huy

lemma measurableSet_minBetween_aux (f : I → ℝ) (s : ℕ → Sign) (sg : Sign) (j : ℕ) :
    MeasurableSet {q : I × I | ∃ m : I,
      IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧ MinSign f s m sg ∧
      ((q.1 : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.1 ≤ u → (u : ℝ) ≤ (ratInterval j).1 →
        f m < f u) ∧
      ((ratInterval j).2 < (q.2 : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) → u ≤ q.2 →
        f m < f u)} := by
  by_cases h : ∃ m : I, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧ MinSign f s m sg
  · obtain ⟨m₀, hU₀, hms₀⟩ := h
    have : {q : I × I | ∃ m : I,
      IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧ MinSign f s m sg ∧
      ((q.1 : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.1 ≤ u → (u : ℝ) ≤ (ratInterval j).1 →
        f m < f u) ∧
      ((ratInterval j).2 < (q.2 : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) → u ≤ q.2 →
        f m < f u)} =
      {x : I | (x : ℝ) < (ratInterval j).1 ∧ ∀ u : I, x ≤ u → (u : ℝ) ≤ (ratInterval j).1 →
        f m₀ < f u} ×ˢ
      {y : I | (ratInterval j).2 < (y : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) → u ≤ y →
        f m₀ < f u} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod]
      constructor
      · rintro ⟨m, hU, -, hx, hy⟩
        have hm : m = m₀ := by
          by_contra hne
          have h1 := hU.2.2 m₀ hU₀.1.le hU₀.2.1.le (Ne.symm hne)
          have h2 := hU₀.2.2 m hU.1.le hU.2.1.le hne
          exact lt_asymm h1 h2
        subst hm
        exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨m₀, hU₀, hms₀, hx, hy⟩
    rw [this]
    exact (ordConnected_minBetween_left f _ m₀).measurableSet.prod
      (ordConnected_minBetween_right f _ m₀).measurableSet
  · have : {q : I × I | ∃ m : I,
      IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧ MinSign f s m sg ∧
      ((q.1 : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.1 ≤ u → (u : ℝ) ≤ (ratInterval j).1 →
        f m < f u) ∧
      ((ratInterval j).2 < (q.2 : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) → u ≤ q.2 →
        f m < f u)} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, hU, hms, -⟩
      exact h ⟨m, hU, hms⟩
    rw [this]
    exact MeasurableSet.empty

/-- Faithfulness lemma: for every `f` and `s`, the set of pairs `(x, y)` such that the minimum of
`f` on `[x, y]` is reached at a unique interior point carrying sign `sg` is Borel. -/
theorem measurableSet_minBetween (f : I → ℝ) (s : ℕ → Sign) (sg : Sign) :
    MeasurableSet {q : I × I | MinBetween f s q.1 q.2 sg} := by
  rw [minBetween_eq_iUnion]
  exact MeasurableSet.iUnion fun j => measurableSet_minBetween_aux f s sg j

lemma measurableSet_excPrec_aux (f : I → ℝ) (s : ℕ → Sign) :
    {q : I × I | ExcPrec f s q.1 q.2} =
      {q : I × I | MinBetween f s q.1 q.2 Sign.plus} ∪
        Prod.swap ⁻¹' {q : I × I | MinBetween f s q.1 q.2 Sign.minus} := by
  ext q
  simp [ExcPrec]

/-- Faithfulness lemma: the relation `◁` of (1.1) is a Borel subset of `[0,1]²`. -/
theorem measurableSet_excPrec (f : I → ℝ) (s : ℕ → Sign) :
    MeasurableSet {q : I × I | ExcPrec f s q.1 q.2} := by
  rw [measurableSet_excPrec_aux]
  exact (measurableSet_minBetween f s _).union (measurable_swap (measurableSet_minBetween f s _))


end LISPowerLaw

end
