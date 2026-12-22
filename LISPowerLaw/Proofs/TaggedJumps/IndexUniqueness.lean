module

public import LISPowerLaw.Proofs.Regularity.Core
public import LISPowerLaw.Frozen.D12_ratInterval

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- Every strict interior local minimum is the unique minimizer on some enumerated rational
interval. -/
theorem exists_ratInterval_uniqueMin_of_strictLocalMin
    {e : C(I, ℝ)} {m : I} (hm : m ∈ Set.Ioo (0 : I) 1)
    (hlocal : IsLocalMin (fun u : I => e u) m)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e) :
    ∃ j : ℕ, IsUniqueMinOn e (ratInterval j).1 (ratInterval j).2 m := by
  obtain ⟨ε, hε, hstrict⟩ := hreg.1 m
    (by exact_mod_cast hm.1) (by exact_mod_cast hm.2) hlocal
  obtain ⟨a, ham, ham'⟩ :=
    exists_rat_btwn (show (m : ℝ) - ε < (m : ℝ) by linarith)
  obtain ⟨b, hbm, hbm'⟩ :=
    exists_rat_btwn (show (m : ℝ) < (m : ℝ) + ε by linarith)
  let j : ℕ := (Denumerable.eqv (ℚ × ℚ)) (a, b)
  have hj : ratInterval j = (a, b) := by
    dsimp [j, ratInterval]
    exact (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, b)
  refine ⟨j, ?_⟩
  have hunique : IsUniqueMinOn e a b m := by
    refine ⟨ham', hbm, ?_⟩
    intro x hax hxb hxm
    have hax' : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
    have hxb' : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
    have hdist : dist (x : ℝ) (m : ℝ) < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hstrict x hdist hxm
  rw [hj]
  exact hunique

/-- Every interior local minimum obtains the sign at its least rational-interval index. -/
theorem exists_minSign_of_strictLocalMin
    (e : C(I, ℝ)) (s : ℕ → Sign) (m : I)
    (hm : m ∈ Set.Ioo (0 : I) 1)
    (hlocal : IsLocalMin (fun u : I => e u) m)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e) :
    ∃ sg : Sign, MinSign e s m sg := by
  classical
  obtain ⟨j, hj⟩ := exists_ratInterval_uniqueMin_of_strictLocalMin hm hlocal hreg
  let Q : ℕ → Prop := fun i => IsUniqueMinOn e (ratInterval i).1 (ratInterval i).2 m
  have hQ : ∃ i, Q i := ⟨j, hj⟩
  let i := Nat.find hQ
  have hi : Q i := Nat.find_spec hQ
  refine ⟨s i, ⟨i, hi, ?_, rfl⟩⟩
  intro k hki hk
  exact Nat.find_min hQ hki hk

/-- Two unique minimizers on the same interval are equal. -/
theorem uniqueMinOn_eq {f : I → ℝ} {a b : ℝ} {m n : I}
    (hm : IsUniqueMinOn f a b m) (hn : IsUniqueMinOn f a b n) :
    m = n := by
  by_contra hne
  have hmn : f m < f n := hm.2.2 n hn.1.le hn.2.1.le (Ne.symm hne)
  have hnm : f n < f m := hn.2.2 m hm.1.le hm.2.1.le hne
  exact (not_lt_of_ge hnm.le) hmn
/-- A unique minimum on an interval is a local minimum. -/
theorem uniqueMinOn_isLocalMin {f : I → ℝ} {a b : ℝ} {m : I}
    (h : IsUniqueMinOn f a b m) : IsLocalMin f m := by
  change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
  let ε := min ((m : ℝ) - a) (b - (m : ℝ))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2.1)
  apply Filter.mem_of_superset (Metric.ball_mem_nhds m hε)
  intro u hu
  have hd : dist (u : ℝ) (m : ℝ) < ε := by
    simpa only [Subtype.dist_eq] using (Metric.mem_ball.mp hu)
  have hdabs : |(u : ℝ) - (m : ℝ)| < ε := by
    simpa only [Real.dist_eq] using hd
  have hleft : |(u : ℝ) - (m : ℝ)| < (m : ℝ) - a :=
    hdabs.trans_le (min_le_left _ _)
  have hright : |(u : ℝ) - (m : ℝ)| < b - (m : ℝ) :=
    hdabs.trans_le (min_le_right _ _)
  have hbounds : a < (u : ℝ) ∧ (u : ℝ) < b := by
    rcases abs_lt.mp hleft with ⟨hleft, _⟩
    rcases abs_lt.mp hright with ⟨_, hright⟩
    constructor <;> nlinarith
  by_cases huEq : u = m
  · simp [huEq]
  · exact (h.2.2 u hbounds.1.le hbounds.2.le huEq).le

/-- Every `MinSign` index certifies an interior local minimum. -/
theorem minSign_isLocalMin {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg : Sign}
    (h : MinSign f s m sg) : IsLocalMin f m := by
  obtain ⟨j, hj, _, _⟩ := h
  exact uniqueMinOn_isLocalMin hj

/-- Regularity makes the interior local minimum at a given height unique. -/
theorem interiorLocalMin_eq_of_value_eq (e : C(I, ℝ))
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    {m n : I}
    (hm : m ∈ Set.Ioo (0 : I) 1) (hn : n ∈ Set.Ioo (0 : I) 1)
    (hminm : IsLocalMin (fun u : I => e u) m)
    (hminn : IsLocalMin (fun u : I => e u) n)
    (hvalue : e m = e n) :
    m = n := by
  by_contra hne
  exact hreg.2 m n hm.1 hm.2 hn.1 hn.2 hminm hminn hne hvalue
/-- Under regularity, two `MinSign` minima at the same height coincide. -/
theorem minSign_eq_of_same_value (e : C(I, ℝ)) (s : ℕ → Sign)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    {m n : I} (hm : m ∈ Set.Ioo (0 : I) 1) (hn : n ∈ Set.Ioo (0 : I) 1)
    {sg₁ sg₂ : Sign} (hmSign : MinSign e s m sg₁) (hnSign : MinSign e s n sg₂)
    (hvalue : e m = e n) :
    m = n := by
  exact interiorLocalMin_eq_of_value_eq e hreg hm hn
    (minSign_isLocalMin hmSign) (minSign_isLocalMin hnSign) hvalue

/-- A fixed local minimum receives only one sign through the least-index rule. -/
theorem minSign_sign_unique {f : I → ℝ} {s : ℕ → Sign} {m : I}
    {sg₁ sg₂ : Sign} (h₁ : MinSign f s m sg₁) (h₂ : MinSign f s m sg₂) :
    sg₁ = sg₂ := by
  obtain ⟨j, hj, hleastj, hsignj⟩ := h₁
  obtain ⟨k, hk, hleastk, hsignk⟩ := h₂
  have hindex : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact hleastk j hjk hj
    · exact hleastj k hkj hk
  subst k
  exact hsignj.symm.trans hsignk

end LISPowerLaw.Proofs.TaggedJumps

end
