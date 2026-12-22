module

public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.ExcursionRegularity.Density
public import LISPowerLaw.Proofs.ExcursionRegularity.Split

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma21

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

theorem lem2_1_a_local_minima
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P,
      let L := {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (e ω) m}
      (∀ m ∈ L, ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u) ∧
        L.Countable ∧ Set.InjOn (e ω) L ∧ Dense L := by
  filter_upwards [LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he,
    LISPowerLaw.Proofs.ExcursionRegularity.ae_dense_localMin e he_meas he] with ω hprops hdense
  let L : Set I := {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (e ω) m}
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hmint, hmin⟩ := hm
    obtain ⟨ε, hε, hstrict⟩ := hprops.1 m (by exact_mod_cast hmint.1)
      (by exact_mod_cast hmint.2) hmin
    have hball : ∀ᶠ u : I in 𝓝 m, dist (u : ℝ) (m : ℝ) < ε := by
      filter_upwards [Metric.ball_mem_nhds m hε] with u hu
      have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
      simpa only [Metric.mem_ball, hdist] using hu
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hne
    exact hstrict u hu hne
  · classical
    let D : Type := {m : I // m ∈ L}
    let enc (z : D) : ℚ × ℚ := by
      let hex := LISPowerLaw.Proofs.ExcursionRegularity.exists_rational_interval_isolating_localMin
        (e ω) hprops z.2.1.1 z.2.1.2 z.2.2
      exact (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    have henc (z : D) :
        0 < (enc z).1 ∧ (enc z).1 < (z.1 : ℝ) ∧ (z.1 : ℝ) < (enc z).2 ∧
        ((enc z).2 : ℝ) < 1 ∧ ∀ t : I, (enc z).1 ≤ (t : ℝ) → (t : ℝ) ≤ (enc z).2 →
          t ≠ z.1 → e ω z.1 < e ω t := by
      dsimp [enc]
      let hex := LISPowerLaw.Proofs.ExcursionRegularity.exists_rational_interval_isolating_localMin
        (e ω) hprops z.2.1.1 z.2.1.2 z.2.2
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_, hspec.2.2.2.2⟩
      exact_mod_cast hspec.2.2.2.1
    have hinj : Function.Injective enc := by
      intro z w heq
      by_contra hne
      have hz := henc z
      have hw := henc w
      have hneval : z.1 ≠ w.1 := by
        intro h
        exact hne (Subtype.ext h)
      have hep := congrArg Prod.fst heq
      have heq₂ := congrArg Prod.snd heq
      have hzlt := hz.2.2.2.2 w.1 (by
        have hlt : (enc z).1 < (w.1 : ℝ) := calc
          ((enc z).1 : ℝ) = (enc w).1 := by exact_mod_cast hep
          _ < (w.1 : ℝ) := hw.2.1
        exact hlt.le)
        (by
          have hlt : (w.1 : ℝ) < (enc z).2 := calc
            (w.1 : ℝ) < (enc w).2 := hw.2.2.1
            _ = (enc z).2 := by exact_mod_cast heq₂.symm
          exact hlt.le) (Ne.symm hneval)
      have hwlt := hw.2.2.2.2 z.1 (by
        have hlt : (enc w).1 < (z.1 : ℝ) := calc
          ((enc w).1 : ℝ) = (enc z).1 := by exact_mod_cast hep.symm
          _ < (z.1 : ℝ) := hz.2.1
        exact hlt.le)
        (by
          have hlt : (z.1 : ℝ) < (enc w).2 := calc
            (z.1 : ℝ) < (enc z).2 := hz.2.2.1
            _ = (enc w).2 := by exact_mod_cast heq₂
          exact hlt.le) hneval
      exact (not_lt_of_gt hzlt) hwlt
    apply Set.countable_iff_exists_injective.mpr
    refine ⟨fun z => Encodable.encode (enc z), ?_⟩
    intro z w heq
    exact hinj (Encodable.encode_injective heq)
  · intro m hm n hn hmn
    by_contra hne
    exact (hprops.2 m n (by exact_mod_cast hm.1.1) (by exact_mod_cast hm.1.2)
      (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2) hm.2 hn.2 hne) hmn
  · have hremove : Dense ({m : I | IsLocalMin (e ω) m} \ ({0} ∪ {1})) :=
      hdense.sdiff_finite (Set.finite_singleton 0 |>.union (Set.finite_singleton 1))
    apply hremove.mono
    intro m hm
    rcases hm with ⟨hmin, hne⟩
    have hm0 : m ≠ 0 := by intro h; exact hne (Or.inl h)
    have hm1 : m ≠ 1 := by intro h; exact hne (Or.inr h)
    constructor
    · constructor
      · exact lt_of_le_of_ne m.2.1 (Ne.symm hm0)
      · exact lt_of_le_of_ne m.2.2 hm1
    · exact hmin

end LISPowerLaw.Proofs.Paper.Lemma21

end
