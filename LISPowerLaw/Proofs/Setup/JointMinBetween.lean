module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Setup

open LISPowerLaw

private lemma exists_isClosed {W : Type*} [TopologicalSpace W] {P : W × I → Prop}
    (h : IsClosed {p | P p}) : IsClosed {w | ∃ u, P (w, u)} := by
  have := isClosedMap_fst_of_compactSpace (X := W) (Y := I) _ h
  convert this using 1
  ext w; simp

/-- Smallest minimiser over `K` (junk value `⊤` if `K` is empty). -/
private noncomputable def argminOn (K : Set I) (f : C(I, ℝ)) : I :=
  sInf {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u}

private lemma measurable_argminOn (K : Set I) (hK : IsClosed K) :
    Measurable (argminOn K) := by
  refine measurable_of_Iic fun c => ?_
  by_cases hKe : K.Nonempty
  · have hCc : IsCompact (K ∩ Set.Iic c) := (hK.inter isClosed_Iic).isCompact
    have key : ∀ f : C(I, ℝ), argminOn K f ≤ c ↔
        (K ∩ Set.Iic c).Nonempty ∧ ∀ u ∈ K, ∃ s ∈ K ∩ Set.Iic c, f s ≤ f u := by
      intro f
      have hS : IsClosed {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} := by
        have : {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} = K ∩ ⋂ u ∈ K, {s : I | f s ≤ f u} := by
          ext s; simp
        rw [this]
        exact hK.inter (isClosed_biInter fun u _ => isClosed_le f.continuous continuous_const)
      obtain ⟨m, hmK, hm⟩ := hK.isCompact.exists_isMinOn hKe f.continuous.continuousOn
      have hne : {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u}.Nonempty :=
        ⟨m, hmK, fun u hu => hm hu⟩
      have hmem := hS.csInf_mem hne (OrderBot.bddBelow _)
      constructor
      · intro h
        exact ⟨⟨_, hmem.1, h⟩, fun u hu => ⟨_, ⟨hmem.1, h⟩, hmem.2 u hu⟩⟩
      · rintro ⟨hne', h⟩
        obtain ⟨s0, hs0, hmin⟩ := hCc.exists_isMinOn hne' f.continuous.continuousOn
        have hs : s0 ∈ {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} := by
          refine ⟨hs0.1, fun u hu => ?_⟩
          obtain ⟨s, hsC, hsu⟩ := h u hu
          exact (hmin hsC).trans hsu
        exact (csInf_le (OrderBot.bddBelow _) hs).trans hs0.2
    have : argminOn K ⁻¹' Set.Iic c = {_f | (K ∩ Set.Iic c).Nonempty} ∩
        ⋂ u ∈ K, {f : C(I, ℝ) | ∃ s : I, (s ∈ K ∩ Set.Iic c ∧ f s ≤ f u)} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_Iic, key f, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter]
    rw [this]
    refine (MeasurableSet.const _).inter (IsClosed.measurableSet ?_)
    refine isClosed_biInter fun u _ => ?_
    refine exists_isClosed (P := fun p : C(I, ℝ) × I =>
      p.2 ∈ K ∩ Set.Iic c ∧ p.1 p.2 ≤ p.1 u) ?_
    have e1 : IsClosed {p : C(I, ℝ) × I | p.2 ∈ K ∩ Set.Iic c} :=
      IsClosed.preimage (f := fun p : C(I, ℝ) × I => p.2) continuous_snd
        (hK.inter isClosed_Iic)
    have e2 : IsClosed {p : C(I, ℝ) × I | p.1 p.2 ≤ p.1 u} :=
      isClosed_le (continuous_eval) (continuous_eval.comp
        (continuous_fst.prodMk continuous_const))
    exact e1.inter e2
  · have : argminOn K ⁻¹' Set.Iic c = {_f | (⊤ : I) ≤ c} := by
      ext f
      have h0 : {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hs, -⟩; exact hKe ⟨s, hs⟩
      change sInf {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} ≤ c ↔ (⊤ : I) ≤ c
      rw [h0, sInf_empty]
    rw [this]
    exact MeasurableSet.const _

private lemma argminOn_eq {f : C(I, ℝ)} {a b : ℝ} {m : I} (h : IsUniqueMinOn f a b m) :
    argminOn {s : I | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b} f = m := by
  have : {s : I | s ∈ {s : I | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b} ∧
      ∀ u ∈ {s : I | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b}, f s ≤ f u} = {m} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hmin⟩
      by_contra hne
      have h1 := h.2.2 s hs.1 hs.2 hne
      have h2 := hmin m ⟨h.1.le, h.2.1.le⟩
      exact absurd h1 (not_lt.mpr h2)
    · rintro rfl
      refine ⟨⟨h.1.le, h.2.1.le⟩, fun u hu => ?_⟩
      by_cases hum : u = s
      · rw [hum]
      · exact (h.2.2 u hu.1 hu.2 hum).le
  rw [argminOn, this, csInf_singleton]

private lemma measurableSet_isUniqueMinOn (a b : ℝ) :
    MeasurableSet {p : C(I, ℝ) × I | IsUniqueMinOn (⇑p.1) a b p.2} := by
  have h1 : IsOpen {p : C(I, ℝ) × I | a < (p.2 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)
  have h2 : IsOpen {p : C(I, ℝ) × I | (p.2 : ℝ) < b} :=
    isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const
  have h3 : MeasurableSet {p : C(I, ℝ) × I | ∀ u : I, a ≤ u → (u : ℝ) ≤ b → u ≠ p.2 →
      p.1 p.2 < p.1 u} := by
    have : {p : C(I, ℝ) × I | ∀ u : I, a ≤ u → (u : ℝ) ≤ b → u ≠ p.2 → p.1 p.2 < p.1 u} =
        (⋃ k : ℕ, {p : C(I, ℝ) × I | ∃ u : I, (a ≤ u ∧ (u : ℝ) ≤ b) ∧
          (1 / ((k : ℝ) + 1) ≤ |(u : ℝ) - p.2| ∧ p.1 u ≤ p.1 p.2)})ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_and,
        not_le]
      constructor
      · intro h k u hu hk
        by_contra hlt
        push Not at hlt
        have hne : u ≠ p.2 := by
          rintro rfl
          simp at hk
          exact absurd hk (not_le.mpr (by positivity))
        exact absurd (h u hu.1 hu.2 hne) (not_lt.mpr hlt)
      · intro h u hau hub hne
        by_contra hle
        push Not at hle
        have hpos : 0 < |(u : ℝ) - p.2| := abs_pos.mpr (sub_ne_zero.mpr
          (fun he => hne (Subtype.ext he)))
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have := h k u ⟨hau, hub⟩ hk.le
        exact absurd hle (not_le.mpr this)
    rw [this]
    refine MeasurableSet.compl (MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_)
    refine exists_isClosed (P := fun r : (C(I, ℝ) × I) × I => (a ≤ r.2 ∧ (r.2 : ℝ) ≤ b) ∧
      (1 / ((k : ℝ) + 1) ≤ |(r.2 : ℝ) - r.1.2| ∧ r.1.1 r.2 ≤ r.1.1 r.1.2)) ?_
    have c1 : Continuous fun r : (C(I, ℝ) × I) × I => (r.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have c2 : Continuous fun r : (C(I, ℝ) × I) × I => ((r.1.2 : I) : ℝ) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
    have c3 : Continuous fun r : (C(I, ℝ) × I) × I => r.1.1 r.2 :=
      continuous_eval.comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
    have c4 : Continuous fun r : (C(I, ℝ) × I) × I => r.1.1 r.1.2 :=
      continuous_eval.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst))
    have d1 : IsClosed {r : (C(I, ℝ) × I) × I | a ≤ (r.2 : ℝ)} := isClosed_le continuous_const c1
    have d2 : IsClosed {r : (C(I, ℝ) × I) × I | (r.2 : ℝ) ≤ b} := isClosed_le c1 continuous_const
    have d3 : IsClosed {r : (C(I, ℝ) × I) × I | 1 / ((k : ℝ) + 1) ≤ |(r.2 : ℝ) - r.1.2|} :=
      isClosed_le continuous_const (c1.sub c2).abs
    have d4 : IsClosed {r : (C(I, ℝ) × I) × I | r.1.1 r.2 ≤ r.1.1 r.1.2} := isClosed_le c3 c4
    exact (d1.inter d2).inter (d3.inter d4)
  exact h1.measurableSet.inter (h2.measurableSet.inter h3)

private lemma measurableSet_left (a : ℝ) :
    MeasurableSet {p : (C(I, ℝ) × I) × I | (p.2 : ℝ) < a ∧
      ∀ u : I, p.2 ≤ u → (u : ℝ) ≤ a → p.1.1 p.1.2 < p.1.1 u} := by
  have hx : Continuous fun r : ((C(I, ℝ) × I) × I) × I => ((r.1.2 : I) : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous fun r : ((C(I, ℝ) × I) × I) × I => ((r.2 : I) : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have c3 : Continuous fun r : ((C(I, ℝ) × I) × I) × I => r.1.1.1 r.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)
  have c4 : Continuous fun r : ((C(I, ℝ) × I) × I) × I => r.1.1.1 r.1.1.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  have hcl : IsClosed {w : (C(I, ℝ) × I) × I | ∃ u : I, ((w.2 : ℝ) ≤ u ∧ (u : ℝ) ≤ a) ∧
      w.1.1 u ≤ w.1.1 w.1.2} := by
    refine exists_isClosed (P := fun r : ((C(I, ℝ) × I) × I) × I =>
      ((r.1.2 : ℝ) ≤ r.2 ∧ (r.2 : ℝ) ≤ a) ∧ r.1.1.1 r.2 ≤ r.1.1.1 r.1.1.2) ?_
    exact ((isClosed_le hx hu).inter (isClosed_le hu continuous_const)).inter (isClosed_le c3 c4)
  have hop : IsOpen {p : (C(I, ℝ) × I) × I | (p.2 : ℝ) < a} :=
    isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const
  have : {p : (C(I, ℝ) × I) × I | (p.2 : ℝ) < a ∧
      ∀ u : I, p.2 ≤ u → (u : ℝ) ≤ a → p.1.1 p.1.2 < p.1.1 u} =
      {p : (C(I, ℝ) × I) × I | (p.2 : ℝ) < a} ∩ {w : (C(I, ℝ) × I) × I | ∃ u : I,
        ((w.2 : ℝ) ≤ u ∧ (u : ℝ) ≤ a) ∧ w.1.1 u ≤ w.1.1 w.1.2}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists, not_and,
      not_le, Subtype.coe_le_coe]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h u hu1; exact h u hu1.1 hu1.2
    · intro h u hu1 hu2; exact h u ⟨hu1, hu2⟩
  rw [this]
  exact hop.measurableSet.inter hcl.measurableSet.compl

private lemma measurableSet_right (b : ℝ) :
    MeasurableSet {p : (C(I, ℝ) × I) × I | b < (p.2 : ℝ) ∧
      ∀ u : I, b ≤ (u : ℝ) → u ≤ p.2 → p.1.1 p.1.2 < p.1.1 u} := by
  have hx : Continuous fun r : ((C(I, ℝ) × I) × I) × I => ((r.1.2 : I) : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous fun r : ((C(I, ℝ) × I) × I) × I => ((r.2 : I) : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have c3 : Continuous fun r : ((C(I, ℝ) × I) × I) × I => r.1.1.1 r.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)
  have c4 : Continuous fun r : ((C(I, ℝ) × I) × I) × I => r.1.1.1 r.1.1.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  have hcl : IsClosed {w : (C(I, ℝ) × I) × I | ∃ u : I, (b ≤ (u : ℝ) ∧ u ≤ w.2) ∧
      w.1.1 u ≤ w.1.1 w.1.2} := by
    refine exists_isClosed (P := fun r : ((C(I, ℝ) × I) × I) × I =>
      (b ≤ (r.2 : ℝ) ∧ r.2 ≤ r.1.2) ∧ r.1.1.1 r.2 ≤ r.1.1.1 r.1.1.2) ?_
    have h1 : IsClosed {r : ((C(I, ℝ) × I) × I) × I | b ≤ (r.2 : ℝ)} :=
      isClosed_le continuous_const hu
    have h2 : IsClosed {r : ((C(I, ℝ) × I) × I) × I | r.2 ≤ r.1.2} :=
      isClosed_le continuous_snd (continuous_snd.comp continuous_fst)
    exact (h1.inter h2).inter (isClosed_le c3 c4)
  have hop : IsOpen {p : (C(I, ℝ) × I) × I | b < (p.2 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)
  have : {p : (C(I, ℝ) × I) × I | b < (p.2 : ℝ) ∧
      ∀ u : I, b ≤ (u : ℝ) → u ≤ p.2 → p.1.1 p.1.2 < p.1.1 u} =
      {p : (C(I, ℝ) × I) × I | b < (p.2 : ℝ)} ∩ {w : (C(I, ℝ) × I) × I | ∃ u : I,
        (b ≤ (u : ℝ) ∧ u ≤ w.2) ∧ w.1.1 u ≤ w.1.1 w.1.2}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists, not_and,
      not_le]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h u hu1; exact h u hu1.1 hu1.2
    · intro h u hu1 hu2; exact h u ⟨hu1, hu2⟩
  rw [this]
  exact hop.measurableSet.inter hcl.measurableSet.compl

private abbrev QQ := (C(I, ℝ) × (ℕ → Sign)) × (I × I)

private lemma measurableSet_minSign (sg : Sign)
    (m : (C(I, ℝ) × (ℕ → Sign)) × (I × I) → I) (hm : Measurable m) :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | MinSign (⇑q.1.1) q.1.2 (m q) sg} := by
  have hf : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have hU : ∀ j : ℕ, MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
      IsUniqueMinOn (⇑q.1.1) (ratInterval j).1 (ratInterval j).2 (m q)} := fun j =>
    (measurableSet_isUniqueMinOn _ _).preimage (hf.prodMk hm)
  have hs : ∀ j : ℕ, MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | q.1.2 j = sg} := by
    intro j
    have : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => q.1.2 j :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    exact this (MeasurableSet.of_discrete (s := {sg}))
  have : {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | MinSign (⇑q.1.1) q.1.2 (m q) sg} =
      ⋃ j : ℕ, ({q : QQ | IsUniqueMinOn (⇑q.1.1) (ratInterval j).1 (ratInterval j).2 (m q)} ∩
        ⋂ i : ℕ, ⋂ (_ : i < j), {q : QQ | IsUniqueMinOn (⇑q.1.1) (ratInterval i).1
          (ratInterval i).2 (m q)}ᶜ) ∩ {q | q.1.2 j = sg} := by
    ext q
    simp only [MinSign, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, and_assoc]
  rw [this]
  refine MeasurableSet.iUnion fun j => ((hU j).inter ?_).inter (hs j)
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hU i).compl

theorem gate_measurableSet_minBetween_joint (sg : Sign) :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
      MinBetween (⇑q.1.1) q.1.2 q.2.1 q.2.2 sg} := by
  have hset : {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
      MinBetween (⇑q.1.1) q.1.2 q.2.1 q.2.2 sg} = ⋃ j : ℕ,
      {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | ∃ m : I,
        IsUniqueMinOn (⇑q.1.1) (ratInterval j).1 (ratInterval j).2 m ∧
        MinSign (⇑q.1.1) q.1.2 m sg ∧
        (((q.2.1 : I) : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.2.1 ≤ u →
          (u : ℝ) ≤ (ratInterval j).1 → q.1.1 m < q.1.1 u) ∧
        ((ratInterval j).2 < ((q.2.2 : I) : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) →
          u ≤ q.2.2 → q.1.1 m < q.1.1 u)} := by
    ext q
    have := Set.ext_iff.mp (minBetween_eq_iUnion (⇑q.1.1) q.1.2 sg) q.2
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using this
  rw [hset]
  refine MeasurableSet.iUnion fun j => ?_
  set K : Set I := {s : I | (ratInterval j).1 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (ratInterval j).2} with hK
  have hKc : IsClosed K := (isClosed_le continuous_const continuous_subtypeVal).inter
    (isClosed_le continuous_subtypeVal continuous_const)
  have hf : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have hμ : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => argminOn K q.1.1 :=
    (measurable_argminOn K hKc).comp hf
  have hx : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have hy : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => q.2.2 :=
    measurable_snd.comp measurable_snd
  have heq : {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | ∃ m : I,
        IsUniqueMinOn (⇑q.1.1) (ratInterval j).1 (ratInterval j).2 m ∧
        MinSign (⇑q.1.1) q.1.2 m sg ∧
        (((q.2.1 : I) : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.2.1 ≤ u →
          (u : ℝ) ≤ (ratInterval j).1 → q.1.1 m < q.1.1 u) ∧
        ((ratInterval j).2 < ((q.2.2 : I) : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) →
          u ≤ q.2.2 → q.1.1 m < q.1.1 u)} =
      {q : QQ | IsUniqueMinOn (⇑q.1.1) (ratInterval j).1 (ratInterval j).2 (argminOn K q.1.1)} ∩
      ({q : QQ | MinSign (⇑q.1.1) q.1.2 (argminOn K q.1.1) sg} ∩
      ({q : QQ | (((q.2.1 : I) : ℝ) < (ratInterval j).1 ∧ ∀ u : I, q.2.1 ≤ u →
          (u : ℝ) ≤ (ratInterval j).1 → q.1.1 (argminOn K q.1.1) < q.1.1 u)} ∩
      {q : QQ | ((ratInterval j).2 < ((q.2.2 : I) : ℝ) ∧ ∀ u : I, (ratInterval j).2 ≤ (u : ℝ) →
          u ≤ q.2.2 → q.1.1 (argminOn K q.1.1) < q.1.1 u)})) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨m, hU, hs, hl, hr⟩
      have hm : argminOn K q.1.1 = m := argminOn_eq hU
      rw [hm]
      exact ⟨hU, hs, hl, hr⟩
    · rintro ⟨hU, hs, hl, hr⟩
      exact ⟨_, hU, hs, hl, hr⟩
  rw [heq]
  have h1 := (measurableSet_isUniqueMinOn (ratInterval j).1 (ratInterval j).2).preimage
    (hf.prodMk hμ)
  have h2 := measurableSet_minSign sg _ hμ
  have h3 := (measurableSet_left (ratInterval j).1).preimage ((hf.prodMk hμ).prodMk hx)
  have h4 := (measurableSet_right (ratInterval j).2).preimage ((hf.prodMk hμ).prodMk hy)
  exact h1.inter (h2.inter (h3.inter h4))


end LISPowerLaw.Setup

end
