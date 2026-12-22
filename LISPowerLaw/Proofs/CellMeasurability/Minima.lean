module

public import Mathlib
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

private lemma exists_isClosed {W : Type*} [TopologicalSpace W] {P : W × I → Prop}
    (h : IsClosed {p | P p}) : IsClosed {w | ∃ u, P (w, u)} := by
  have hproj := isClosedMap_fst_of_compactSpace (X := W) (Y := I) {p | P p} h
  convert hproj using 1
  ext w
  simp

private noncomputable def intervalArgmin (K : Set I) (f : C(I, ℝ)) : I :=
  sInf {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u}

private lemma measurable_intervalArgmin (K : Set I) (hK : IsClosed K) :
    Measurable (intervalArgmin K) := by
  refine measurable_of_Iic fun c => ?_
  by_cases hKe : K.Nonempty
  · have hCc : IsCompact (K ∩ Set.Iic c) := (hK.inter isClosed_Iic).isCompact
    have key : ∀ f : C(I, ℝ), intervalArgmin K f ≤ c ↔
        (K ∩ Set.Iic c).Nonempty ∧ ∀ u ∈ K, ∃ s ∈ K ∩ Set.Iic c, f s ≤ f u := by
      intro f
      have hS : IsClosed {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} := by
        have hrepr : {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} =
            K ∩ ⋂ u ∈ K, {s : I | f s ≤ f u} := by
          ext s
          simp
        rw [hrepr]
        exact hK.inter (isClosed_biInter fun u _ => isClosed_le f.continuous continuous_const)
      obtain ⟨m, hmK, hm⟩ := hK.isCompact.exists_isMinOn hKe f.continuous.continuousOn
      have hne : {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u}.Nonempty :=
        ⟨m, hmK, fun u hu => hm hu⟩
      have hmem := hS.csInf_mem hne (OrderBot.bddBelow _)
      constructor
      · intro hc
        exact ⟨⟨_, hmem.1, hc⟩, fun u hu => ⟨_, ⟨hmem.1, hc⟩, hmem.2 u hu⟩⟩
      · rintro ⟨hne', h⟩
        obtain ⟨s0, hs0, hmin⟩ := hCc.exists_isMinOn hne' f.continuous.continuousOn
        have hs : s0 ∈ {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} := by
          refine ⟨hs0.1, fun u hu => ?_⟩
          obtain ⟨s, hsC, hsu⟩ := h u hu
          exact (hmin hsC).trans hsu
        exact (csInf_le (OrderBot.bddBelow _) hs).trans hs0.2
    have hpre : intervalArgmin K ⁻¹' Set.Iic c =
        {_f | (K ∩ Set.Iic c).Nonempty} ∩
          ⋂ u ∈ K, {f : C(I, ℝ) | ∃ s : I,
            (s ∈ K ∩ Set.Iic c ∧ f s ≤ f u)} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_Iic, key f, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hpre]
    refine (MeasurableSet.const _).inter (IsClosed.measurableSet ?_)
    refine isClosed_biInter fun u _ => ?_
    have hproj : IsClosed {p : C(I, ℝ) × I |
        p.2 ∈ K ∩ Set.Iic c ∧ p.1 p.2 ≤ p.1 u} := by
      have hKc : IsClosed (K ∩ Set.Iic c) := hK.inter isClosed_Iic
      have hset : {p : C(I, ℝ) × I | p.2 ∈ K ∩ Set.Iic c ∧ p.1 p.2 ≤ p.1 u} =
          (Prod.snd ⁻¹' (K ∩ Set.Iic c)) ∩
            {p : C(I, ℝ) × I | p.1 p.2 ≤ p.1 u} := by
        ext p
        rfl
      rw [hset]
      exact (hKc.preimage continuous_snd).inter
        (isClosed_le continuous_eval
          (continuous_eval.comp (continuous_fst.prodMk continuous_const)))
    have hclosed := isClosedMap_fst_of_compactSpace (X := C(I, ℝ)) (Y := I)
      {p : C(I, ℝ) × I | p.2 ∈ K ∩ Set.Iic c ∧ p.1 p.2 ≤ p.1 u} hproj
    convert hclosed using 1
    ext f
    simp
  · have hpre : intervalArgmin K ⁻¹' Set.Iic c = {_f | (⊤ : I) ≤ c} := by
      ext f
      have hset : {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hs, _⟩
        exact hKe ⟨s, hs⟩
      change sInf {s : I | s ∈ K ∧ ∀ u ∈ K, f s ≤ f u} ≤ c ↔ (⊤ : I) ≤ c
      rw [hset, sInf_empty]
    rw [hpre]
    exact MeasurableSet.const _

private lemma intervalArgmin_eq {f : C(I, ℝ)} {a b : ℝ} {m : I}
    (h : IsUniqueMinOn f a b m) :
    intervalArgmin {s : I | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b} f = m := by
  have hset : {s : I | s ∈ {s : I | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b} ∧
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
      by_cases hu' : u = s
      · simp [hu']
      · exact (h.2.2 u hu.1 hu.2 hu').le
  rw [intervalArgmin, hset, csInf_singleton]

theorem measurableSet_uniqueMinOn_joint (a b : ℝ) :
    MeasurableSet {p : C(I, ℝ) × I | IsUniqueMinOn (⇑p.1) a b p.2} := by
  have h1 : IsOpen {p : C(I, ℝ) × I | a < (p.2 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)
  have h2 : IsOpen {p : C(I, ℝ) × I | (p.2 : ℝ) < b} :=
    isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const
  have h3 : MeasurableSet {p : C(I, ℝ) × I | ∀ u : I, a ≤ u → (u : ℝ) ≤ b →
      u ≠ p.2 → p.1 p.2 < p.1 u} := by
    have hrepr : {p : C(I, ℝ) × I | ∀ u : I, a ≤ u → (u : ℝ) ≤ b →
        u ≠ p.2 → p.1 p.2 < p.1 u} =
      (⋃ k : ℕ, {p : C(I, ℝ) × I | ∃ u : I,
        (a ≤ u ∧ (u : ℝ) ≤ b) ∧
        (1 / ((k : ℝ) + 1) ≤ |(u : ℝ) - p.2| ∧ p.1 u ≤ p.1 p.2)})ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
        not_and, not_le]
      constructor
      · intro h k u hu hk
        by_contra hlt
        push Not at hlt
        have hne : u ≠ p.2 := by
          intro he
          subst u
          simp at hk
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          linarith
        exact absurd (h u hu.1 hu.2 hne) (not_lt.mpr hlt)
      · intro h u hau hub hne
        by_contra hle
        push Not at hle
        have hpos : 0 < |(u : ℝ) - p.2| := abs_pos.mpr (sub_ne_zero.mpr
          (fun he => hne (Subtype.ext he)))
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have hbad := h k u ⟨hau, hub⟩ hk.le
        exact absurd hle (not_le.mpr hbad)
    rw [hrepr]
    refine MeasurableSet.compl (MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_)
    refine exists_isClosed (P := fun r : (C(I, ℝ) × I) × I =>
      ((a ≤ (r.2 : ℝ) ∧ (r.2 : ℝ) ≤ b) ∧
        (1 / ((k : ℝ) + 1) ≤ |(r.2 : ℝ) - (r.1.2 : ℝ)| ∧
          r.1.1 r.2 ≤ r.1.1 r.1.2))) ?_
    have c1 : Continuous fun r : (C(I, ℝ) × I) × I => (r.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    have c2 : Continuous fun r : (C(I, ℝ) × I) × I => ((r.1.2 : I) : ℝ) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
    have c3 : Continuous fun r : (C(I, ℝ) × I) × I => r.1.1 r.2 :=
      continuous_eval.comp (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
    have c4 : Continuous fun r : (C(I, ℝ) × I) × I => r.1.1 r.1.2 :=
      continuous_eval.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst))
    have d1 : IsClosed {r : (C(I, ℝ) × I) × I | a ≤ (r.2 : ℝ)} :=
      isClosed_le continuous_const c1
    have d2 : IsClosed {r : (C(I, ℝ) × I) × I | (r.2 : ℝ) ≤ b} :=
      isClosed_le c1 continuous_const
    have d3 : IsClosed {r : (C(I, ℝ) × I) × I |
        1 / ((k : ℝ) + 1) ≤ |(r.2 : ℝ) - r.1.2|} :=
      isClosed_le continuous_const (c1.sub c2).abs
    have d4 : IsClosed {r : (C(I, ℝ) × I) × I | r.1.1 r.2 ≤ r.1.1 r.1.2} :=
      isClosed_le c3 c4
    exact (d1.inter d2).inter (d3.inter d4)
  exact h1.measurableSet.inter (h2.measurableSet.inter h3)

/-- A measurable first minimizer on a fixed rational interval; on paths with a unique
minimizer, it selects that minimizer. -/
theorem exists_measurable_ratIntervalMin (j : ℕ) :
    ∃ M : C(I, ℝ) → I, Measurable M ∧
      MeasurableSet {f : C(I, ℝ) | ∃ m : I,
        IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m} ∧
      ∀ (f : C(I, ℝ)) (m : I),
        IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m → M f = m := by
  let K : Set I := {s | (ratInterval j).1 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (ratInterval j).2}
  have hK : IsClosed K := by
    dsimp [K]
    exact isClosed_le continuous_const continuous_subtypeVal |>.inter
      (isClosed_le continuous_subtypeVal continuous_const)
  refine ⟨intervalArgmin K, measurable_intervalArgmin K hK, ?_, ?_⟩
  · have hset : {f : C(I, ℝ) | ∃ m : I,
      IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m} =
      {f | (f, intervalArgmin K f) ∈
        {p : C(I, ℝ) × I | IsUniqueMinOn p.1 (ratInterval j).1 (ratInterval j).2 p.2}} := by
      ext f
      constructor
      · rintro ⟨m, hm⟩
        change IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2
          (intervalArgmin K f)
        rw [intervalArgmin_eq hm]
        exact hm
      · intro hf
        exact ⟨intervalArgmin K f, hf⟩
    rw [hset]
    exact measurableSet_uniqueMinOn_joint _ _ |>.preimage
      ((measurable_id.prodMk (measurable_intervalArgmin K hK)))
  · intro f m hm
    exact intervalArgmin_eq hm

end LISPowerLaw.Proofs.CellMeasurability

end
