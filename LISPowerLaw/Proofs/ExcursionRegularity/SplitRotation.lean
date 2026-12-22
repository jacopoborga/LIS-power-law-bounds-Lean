module

public import LISPowerLaw.Proofs.ExcursionRegularity.SplitNoise
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.BridgeDecomp.CyclicShift

/-! Rotation and vertical-translation lemmas for split regularity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.Regularity
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

/-- Before the cyclic seam, the shifted path is the original path at translated time,
up to its subtracted base value. -/
theorem cyclicShiftUnitInterval_eval_no_wrap (f : C(I, ℝ)) {τ t : I}
    (hτt₀ : 0 ≤ (τ : ℝ) + (t : ℝ)) (hτt₁ : (τ : ℝ) + (t : ℝ) < 1) :
    cyclicShiftUnitInterval f τ t =
      f ⟨(τ : ℝ) + (t : ℝ), hτt₀, hτt₁.le⟩ - f τ := by
  unfold cyclicShiftUnitInterval
  exact congrArg (fun s : I => f s - f τ)
    (Subtype.ext (rotateUnitInterval_eq_of_add_lt hτt₀ hτt₁))
/-- For an original time after the cut, its translated cyclic time evaluates to the same
bridge value, including at the seam when the bridge endpoints agree. -/
theorem cyclicShiftUnitInterval_eval_subtime (f : C(I, ℝ)) {τ t : I}
    (hτt : τ ≤ t) (hend : f 0 = f 1) :
    cyclicShiftUnitInterval f τ
      ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτt),
        by have := t.property.2; have := τ.property.1; linarith⟩ = f t - f τ := by
  let u : I := ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτt), by
    have := t.property.2
    have := τ.property.1
    linarith⟩
  have hu : u = ⟨(t : ℝ) - (τ : ℝ),
      sub_nonneg.mpr (by exact_mod_cast hτt), by
        have := t.property.2
        have := τ.property.1
        linarith⟩ := rfl
  have hsum : (τ : ℝ) + (u : ℝ) = (t : ℝ) := by
    dsimp [u]
    ring
  change cyclicShiftUnitInterval f τ u = f t - f τ
  by_cases ht : (t : ℝ) < 1
  · have hEval := cyclicShiftUnitInterval_eval_no_wrap f
      (by rw [hsum]; exact t.property.1) (by rw [hsum]; exact ht)
    simpa [u, hsum] using hEval
  · have htEq : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
    have htI : t = 1 := Subtype.ext htEq
    have hsumOne : (τ : ℝ) + (u : ℝ) = 1 := by rw [hsum, htEq]
    have hsumLtTwo : (τ : ℝ) + (u : ℝ) < 2 := by
      rw [hsumOne]
      norm_num
    have hrot : rotateUnitInterval τ u = (0 : I) := by
      apply Subtype.ext
      have hrotVal := rotateUnitInterval_eq_of_add_gt_one
        (by rw [hsumOne]) hsumLtTwo
      change (rotateUnitInterval τ u : ℝ) = 0
      rw [hrotVal, hsumOne]
      norm_num
    have hEval : cyclicShiftUnitInterval f τ u = f 0 - f τ := by
      simp [cyclicShiftUnitInterval, hrot]
    rw [htI, ← hend]
    exact hEval
/-- Composing two cyclic shifts adds their cut parameters modulo one. -/
theorem cyclicShiftUnitInterval_compose (f F : C(I, ℝ)) (τ δ t : I)
    (hF : ∀ s : I, F s = cyclicShiftUnitInterval f τ s) :
    cyclicShiftUnitInterval F δ t =
      cyclicShiftUnitInterval f (rotateUnitInterval τ δ) t := by
  change F (rotateUnitInterval δ t) - F δ =
    f (rotateUnitInterval (rotateUnitInterval τ δ) t) -
      f (rotateUnitInterval τ δ)
  rw [hF (rotateUnitInterval δ t), hF δ]
  change (f (rotateUnitInterval τ (rotateUnitInterval δ t)) - f τ) -
      (f (rotateUnitInterval τ δ) - f τ) = _
  rw [LISPowerLaw.Proofs.BridgeDecomp.rotateUnitInterval_compose τ δ t]
  ring

/-- A local minimum away from the cyclic seam remains a local minimum after rotating the path. -/
theorem isLocalMin_cyclicShiftUnitInterval {f F : C(I, ℝ)} {τ m : I}
    (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1) (hτm : τ ≤ m)
    (hF : ∀ t : I, F t = cyclicShiftUnitInterval f τ t)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    IsLocalMin (fun t : I => F t)
      ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτm),
        by have := m.property.2; have := τ.property.1; linarith⟩ := by
  let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτm), by
    have := m.property.2
    have := τ.property.1
    linarith⟩
  have hsum : (τ : ℝ) + (m' : ℝ) = (m : ℝ) := by
    dsimp [m']
    ring
  have hfloorM : ⌊(m : ℝ)⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast hm₀.le, by simpa using hm₁⟩
  have hfloor : ⌊(τ : ℝ) + (m' : ℝ)⌋ = 0 := by rw [hsum, hfloorM]
  have hnotfloor : (τ : ℝ) + (m' : ℝ) ≠
      ((⌊(τ : ℝ) + (m' : ℝ)⌋ : ℤ) : ℝ) := by
    rw [hsum, hfloorM]
    exact ne_of_gt (by exact_mod_cast hm₀)
  have hsumCont : ContinuousAt (fun x : ℝ => (τ : ℝ) + x) (m' : ℝ) :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => (τ : ℝ)) (m' : ℝ)).add
      continuousAt_id
  have hfractTrans : ContinuousAt (fun x : ℝ => Int.fract ((τ : ℝ) + x)) (m' : ℝ) :=
    (continuousAt_fract hnotfloor).comp hsumCont
  have hfrac : ContinuousAt (fun t : I => Int.fract ((τ : ℝ) + (t : ℝ))) m' := by
    exact hfractTrans.comp
      (continuousAt_subtypeVal : ContinuousAt (fun t : I => (t : ℝ)) m')
  have hrot : ContinuousAt (fun t : I => rotateUnitInterval τ t) m' := by
    unfold rotateUnitInterval
    exact continuous_projIcc.continuousAt.comp hfrac
  have hrotpoint : rotateUnitInterval τ m' = m := by
    apply Subtype.ext
    rw [rotateUnitInterval_eq_of_add_lt (add_nonneg τ.property.1 m'.property.1)
      (by rw [hsum]; exact hm₁)]
    exact hsum
  have hmin' : IsLocalMin (fun t : I => f t) (rotateUnitInterval τ m') :=
    hrotpoint.symm ▸ hmin
  have hloc := IsLocalMin.comp_continuous hmin' hrot
  change IsLocalMin (fun t : I => F t) m'
  change ∀ᶠ t : I in 𝓝 m', F m' ≤ F t
  filter_upwards [hloc] with t ht
  rw [hF m', hF t]
  unfold cyclicShiftUnitInterval
  exact sub_le_sub_right ht _

/-- Strict sublevel points on both sides of a minimum survive a cyclic cut placed strictly before
the left sublevel boundary. -/
theorem belowSets_cyclicShift_beforeLeftBoundary {f F : C(I, ℝ)} {τ m : I}
    (hm₁ : (m : ℝ) < 1)
    (hτg : (τ : ℝ) < (excursionLeftBoundary f m : ℝ))
    (hend : f 0 = f 1)
    (hF : ∀ t : I, F t = cyclicShiftUnitInterval f τ t)
    (hbelow : ({t : I | t ≤ m ∧ f t < f m}).Nonempty ∧
      ({t : I | m ≤ t ∧ f t < f m}).Nonempty) :
    ({t : I | t ≤ ⟨(m : ℝ) - (τ : ℝ),
        sub_nonneg.mpr (by
          have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
          exact_mod_cast le_trans (le_of_lt hτg) hgM),
        by have := m.property.2; have := τ.property.1; linarith⟩ ∧
        F t < F ⟨(m : ℝ) - (τ : ℝ),
          sub_nonneg.mpr (by
            have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
            exact_mod_cast le_trans (le_of_lt hτg) hgM),
          by have := m.property.2; have := τ.property.1; linarith⟩}).Nonempty ∧
      ({t : I | ⟨(m : ℝ) - (τ : ℝ),
          sub_nonneg.mpr (by
            have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
            exact_mod_cast le_trans (le_of_lt hτg) hgM),
          by have := m.property.2; have := τ.property.1; linarith⟩ ≤ t ∧
        F t < F ⟨(m : ℝ) - (τ : ℝ),
          sub_nonneg.mpr (by
            have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
            exact_mod_cast le_trans (le_of_lt hτg) hgM),
          by have := m.property.2; have := τ.property.1; linarith⟩}).Nonempty := by
  let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
    have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
    exact_mod_cast le_trans (le_of_lt hτg) hgM), by
      have := m.property.2
      have := τ.property.1
      linarith⟩
  have hτm : τ ≤ m := by
    apply Subtype.coe_le_coe.mpr
    exact le_trans (le_of_lt hτg) (by exact_mod_cast excursionLeftBoundary_le f m)
  have hleftSet : ({t : I | t ≤ m ∧ f t < f m}).Nonempty := hbelow.1
  have hτlt : τ < excursionLeftBoundary f m := by
    exact_mod_cast hτg
  obtain ⟨s, hs, hτs⟩ := exists_lt_of_lt_csSup hleftSet hτlt
  let u : I := ⟨(s : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτs.le),
    by
      have hsM : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs.1
      have := m.property.2
      have := τ.property.1
      linarith⟩
  have hleftval : F u = f s - f τ := by
    rw [hF u]
    have hsum : (τ : ℝ) + (u : ℝ) = (s : ℝ) := by
      dsimp [u]
      ring
    rw [cyclicShiftUnitInterval_eval_no_wrap f
      (by rw [hsum]; exact s.property.1)
      (by rw [hsum]; exact (by exact_mod_cast hs.1 : (s : ℝ) ≤ (m : ℝ)).trans_lt hm₁)]
    apply congrArg (fun x : ℝ => x - f τ)
    apply congrArg f
    apply Subtype.ext
    exact hsum
  have hmval : F m' = f m - f τ := by
    rw [hF m']
    exact cyclicShiftUnitInterval_eval_subtime f hτm hend
  have hleft' : ({t : I | t ≤ m' ∧ F t < F m'}).Nonempty := by
    refine ⟨u, ?_, ?_⟩
    · apply Subtype.coe_le_coe.mpr
      dsimp [u, m']
      exact sub_le_sub_right (by exact_mod_cast hs.1) _
    · rw [hleftval, hmval]
      exact sub_lt_sub_iff_right _ |>.2 hs.2
  rcases hbelow.2 with ⟨t, hmt, htb⟩
  let v : I := ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast le_trans hτm hmt),
    by
      have := t.property.2
      have := τ.property.1
      linarith⟩
  have hrightval : F v = f t - f τ := by
    rw [hF v]
    exact cyclicShiftUnitInterval_eval_subtime f (le_trans hτm hmt) hend
  have hright' : ({t : I | m' ≤ t ∧ F t < F m'}).Nonempty := by
    refine ⟨v, ?_, ?_⟩
    · apply Subtype.coe_le_coe.mpr
      dsimp [v, m']
      exact sub_le_sub_right (by exact_mod_cast hmt) _
    · rw [hrightval, hmval]
      exact sub_lt_sub_iff_right _ |>.2 htb
  simpa [m'] using And.intro hleft' hright'

/-- The right sublevel boundary translates with a cyclic cut that lies before the minimum.
The equality of bridge endpoints handles the wrap point. -/
theorem excursionRightBoundary_cyclicShift_eq {f F : C(I, ℝ)} {τ m : I}
    (hτm : τ ≤ m) (hm1 : (m : ℝ) < 1) (hend : f 0 = f 1)
    (hF : ∀ t : I, F t = cyclicShiftUnitInterval f τ t)
    (hbelow : ({t : I | m ≤ t ∧ f t < f m}).Nonempty) :
    excursionRightBoundary F
        ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτm),
          by have := m.property.2; have := τ.property.1; linarith⟩ =
      ⟨(excursionRightBoundary f m : ℝ) - (τ : ℝ),
        sub_nonneg.mpr (by
          have hmd : m ≤ excursionRightBoundary f m := le_excursionRightBoundary f m
          exact_mod_cast le_trans hτm hmd),
        by have := (excursionRightBoundary f m).property.2
           have := τ.property.1
           linarith⟩ := by
  let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτm), by
    have := m.property.2
    have := τ.property.1
    linarith⟩
  let d : I := excursionRightBoundary f m
  let d' : I := ⟨(d : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
    have hmd : m ≤ d := le_excursionRightBoundary f m
    exact_mod_cast le_trans hτm hmd), by
      have := d.property.2
      have := τ.property.1
      linarith⟩
  let A : Set I := {t | m ≤ t ∧ f t < f m}
  let A' : Set I := {u | m' ≤ u ∧ F u < F m'}
  have hmemSub (t : I) (ht : τ ≤ t) (hmt : m ≤ t) (hlt : f t < f m) :
      (⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast ht), by
        have := t.property.2
        have := τ.property.1
        linarith⟩ : I) ∈ A' := by
    let u : I := ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast ht), by
      have := t.property.2
      have := τ.property.1
      linarith⟩
    have htu : m' ≤ u := by
      apply Subtype.coe_le_coe.mpr
      dsimp [m', u]
      change (m : ℝ) - (τ : ℝ) ≤ (t : ℝ) - (τ : ℝ)
      exact sub_le_sub_right (by exact_mod_cast hmt) _
    have hval : F u = f t - f τ := by
      rw [hF u]
      exact cyclicShiftUnitInterval_eval_subtime f ht hend
    have hmval : F m' = f m - f τ := by
      rw [hF m']
      exact cyclicShiftUnitInterval_eval_subtime f hτm hend
    change m' ≤ u ∧ F u < F m'
    exact ⟨htu, by rw [hval, hmval]; exact (sub_lt_sub_iff_right _).2 hlt⟩
  have hA'Nonempty : A'.Nonempty := by
    rcases hbelow with ⟨t, hmt, hlt⟩
    exact ⟨⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
      exact_mod_cast le_trans hτm hmt), by
        have := t.property.2
        have := τ.property.1
        linarith⟩, hmemSub t (le_trans hτm hmt) hmt hlt⟩
  have hlow : ∀ u ∈ A', d' ≤ u := by
    intro u hu
    change m' ≤ u ∧ F u < F m' at hu
    by_cases hs : (τ : ℝ) + (u : ℝ) < 1
    · let t : I := ⟨(τ : ℝ) + (u : ℝ), add_nonneg τ.property.1 u.property.1,
        le_of_lt hs⟩
      have hval : F u = f t - f τ := by
        rw [hF u]
        exact cyclicShiftUnitInterval_eval_no_wrap f
          (add_nonneg τ.property.1 u.property.1) hs
      have hmval : F m' = f m - f τ := by
        rw [hF m']
        exact cyclicShiftUnitInterval_eval_subtime f hτm hend
      have htmem : t ∈ A := by
        change m ≤ t ∧ f t < f m
        constructor
        · apply Subtype.coe_le_coe.mpr
          have huR : (m : ℝ) - (τ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
          change (m : ℝ) ≤ (τ : ℝ) + (u : ℝ)
          linarith
        · have hltR : f t - f τ < f m - f τ := by simpa [hval, hmval] using hu.2
          exact (sub_lt_sub_iff_right (f τ)).mp hltR
      have htd : d ≤ t := by
        dsimp [d, excursionRightBoundary]
        exact csInf_le (OrderBot.bddBelow _) htmem
      apply Subtype.coe_le_coe.mpr
      change (d : ℝ) - (τ : ℝ) ≤ (u : ℝ)
      have htdR : (d : ℝ) ≤ (t : ℝ) := by exact_mod_cast htd
      change (d : ℝ) ≤ (τ : ℝ) + (u : ℝ) at htdR
      linarith
    · have hs' : 1 ≤ (τ : ℝ) + (u : ℝ) := le_of_not_gt hs
      apply Subtype.coe_le_coe.mpr
      change (d : ℝ) - (τ : ℝ) ≤ (u : ℝ)
      have hd1 : (d : ℝ) ≤ 1 := d.property.2
      linarith
  have hbound : d' ≤ sInf A' := le_sInf hlow
  have hupper : ∀ t ∈ A, ((sInf A' : I) : ℝ) + (τ : ℝ) ≤ (t : ℝ) := by
    intro t ht
    have htm : m ≤ t := ht.1
    have hmem := hmemSub t (le_trans hτm htm) htm ht.2
    have hInf : sInf A' ≤ ⟨(t : ℝ) - (τ : ℝ),
        sub_nonneg.mpr (by exact_mod_cast le_trans hτm htm), by
          have := t.property.2
          have := τ.property.1
          linarith⟩ := csInf_le (OrderBot.bddBelow _) hmem
    have hInfR : ((sInf A' : I) : ℝ) ≤ (t : ℝ) - (τ : ℝ) := by exact_mod_cast hInf
    linarith
  have hτInf_le_one : (τ : ℝ) + ((sInf A' : I) : ℝ) ≤ 1 := by
    rcases hbelow with ⟨t, hmt, hlt⟩
    have hmem := hmemSub t (le_trans hτm hmt) hmt hlt
    have hInf : (sInf A' : I) ≤ ⟨(t : ℝ) - (τ : ℝ),
        sub_nonneg.mpr (by exact_mod_cast le_trans hτm hmt), by
          have := t.property.2
          have := τ.property.1
          linarith⟩ := csInf_le (OrderBot.bddBelow _) hmem
    have hInfR : ((sInf A' : I) : ℝ) ≤ (t : ℝ) - (τ : ℝ) := by exact_mod_cast hInf
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    linarith
  have hv : (⟨(τ : ℝ) + ((sInf A' : I) : ℝ),
      add_nonneg τ.property.1 (sInf A').property.1, hτInf_le_one⟩ : I) ≤ d := by
    apply le_sInf
    intro t ht
    change (τ : ℝ) + ((sInf A' : I) : ℝ) ≤ (t : ℝ)
    linarith [hupper t ht]
  apply Subtype.ext
  apply le_antisymm
  · apply Subtype.coe_le_coe.mpr
    have hvR : (τ : ℝ) + ((sInf A' : I) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hv
    change ((sInf A' : I) : ℝ) ≤ (d : ℝ) - (τ : ℝ)
    linarith
  · exact hbound

/-- The left boundary translates under a cyclic shift when the cut lies before that
boundary. -/
theorem excursionLeftBoundary_cyclicShift_eq {f F : C(I, ℝ)} {τ m : I}
    (hτg : τ ≤ excursionLeftBoundary f m) (hm1 : (m : ℝ) < 1)
    (hF : ∀ t : I, F t = cyclicShiftUnitInterval f τ t) :
    excursionLeftBoundary F
        ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
          have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
          exact_mod_cast le_trans hτg hgM),
          by have := m.property.2; have := τ.property.1; linarith⟩ =
      ⟨(excursionLeftBoundary f m : ℝ) - (τ : ℝ),
        sub_nonneg.mpr (by exact_mod_cast hτg),
        by have := (excursionLeftBoundary f m).property.2
           have := τ.property.1
           linarith⟩ := by
  let g : I := excursionLeftBoundary f m
  let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
    have hgM : g ≤ m := excursionLeftBoundary_le f m
    exact_mod_cast le_trans hτg hgM), by
      have := m.property.2
      have := τ.property.1
      linarith⟩
  let g' : I := ⟨(g : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast hτg), by
    have := g.property.2
    have := τ.property.1
    linarith⟩
  let A : Set I := {t | t ≤ m ∧ f t < f m}
  let A' : Set I := {u | u ≤ m' ∧ F u < F m'}
  have hτm' : (τ : ℝ) + (m' : ℝ) = (m : ℝ) := by
    dsimp [m']
    ring
  have hmap (t : I) (htτ : τ ≤ t) (htm : t ≤ m) (hlt : f t < f m) :
      (⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast htτ), by
        have := t.property.2
        have := τ.property.1
        linarith⟩ : I) ∈ A' := by
    let u : I := ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast htτ), by
      have := t.property.2
      have := τ.property.1
      linarith⟩
    have htu : u ≤ m' := by
      apply Subtype.coe_le_coe.mpr
      dsimp [u, m']
      exact sub_le_sub_right (by exact_mod_cast htm) _
    have hval : F u = f t - f τ := by
      rw [hF u]
      have hsum : (τ : ℝ) + (u : ℝ) = (t : ℝ) := by
        dsimp [u]
        ring
      have htime :
          (⟨(τ : ℝ) + (u : ℝ), add_nonneg τ.property.1 u.property.1,
          le_of_lt (by rw [hsum]; exact (show (t : ℝ) ≤ (m : ℝ) from by exact_mod_cast htm).trans_lt hm1)⟩ : I) = t := by
        apply Subtype.ext
        exact hsum
      rw [cyclicShiftUnitInterval_eval_no_wrap f
        (by rw [show (τ : ℝ) + (u : ℝ) = (t : ℝ) by dsimp [u]; ring]; exact t.property.1)
        (by
          rw [show (τ : ℝ) + (u : ℝ) = (t : ℝ) by dsimp [u]; ring]
          exact (show (t : ℝ) ≤ (m : ℝ) from by exact_mod_cast htm).trans_lt hm1)]
      rw [htime]
    have hmval : F m' = f m - f τ := by
      rw [hF m']
      have hmPoint :
          (⟨(τ : ℝ) + (m' : ℝ), add_nonneg τ.property.1 m'.property.1,
            (by rw [hτm']; exact hm1.le)⟩ : I) = m := by
        apply Subtype.ext
        exact hτm'
      rw [cyclicShiftUnitInterval_eval_no_wrap f
        (add_nonneg τ.property.1 m'.property.1) (by rw [hτm']; exact hm1)]
      simp [hmPoint]
    have hlt' : f t - f τ < f m - f τ := (sub_lt_sub_iff_right (f τ)).2 hlt
    change u ≤ m' ∧ F u < F m'
    exact ⟨htu, by rw [hval, hmval]; exact hlt'⟩
  have hupperA' : ∀ u ∈ A', u ≤ g' := by
    intro u hu
    change u ≤ m' ∧ F u < F m' at hu
    let t : I := ⟨(τ : ℝ) + (u : ℝ), add_nonneg τ.property.1 u.property.1, by
      have huR : (u : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hu.1
      have huR' : (u : ℝ) ≤ (m' : ℝ) := huR
      exact (lt_of_le_of_lt (by linarith [huR', hτm']) hm1).le⟩
    have htτ : τ ≤ t := by
      apply Subtype.coe_le_coe.mpr
      change (τ : ℝ) ≤ (τ : ℝ) + (u : ℝ)
      exact le_add_of_nonneg_right u.property.1
    have htm : t ≤ m := by
      apply Subtype.coe_le_coe.mpr
      change (τ : ℝ) + (u : ℝ) ≤ (m : ℝ)
      have huR : (u : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hu.1
      rw [← hτm']
      change (τ : ℝ) + (u : ℝ) ≤ (τ : ℝ) + (m' : ℝ)
      linarith
    have hval : F u = f t - f τ := by
      rw [hF u]
      have huR : (u : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hu.1
      have hsumlt : (τ : ℝ) + (u : ℝ) < 1 := by
        linarith [huR, hτm', hm1]
      exact cyclicShiftUnitInterval_eval_no_wrap f (add_nonneg τ.property.1 u.property.1) hsumlt
    have hmval : F m' = f m - f τ := by
      rw [hF m']
      have hmPoint :
          (⟨(τ : ℝ) + (m' : ℝ), add_nonneg τ.property.1 m'.property.1,
            (by rw [hτm']; exact hm1.le)⟩ : I) = m := by
        apply Subtype.ext
        exact hτm'
      rw [cyclicShiftUnitInterval_eval_no_wrap f
        (add_nonneg τ.property.1 m'.property.1) (by rw [hτm']; exact hm1)]
      simp [hmPoint]
    have hlt : f t < f m := (sub_lt_sub_iff_right (f τ)).mp (by
      simpa [hval, hmval] using hu.2)
    have htA : t ∈ A := ⟨htm, hlt⟩
    have htg : t ≤ g := by
      dsimp [g, excursionLeftBoundary, A]
      exact le_sSup htA
    apply Subtype.coe_le_coe.mpr
    have htval : (t : ℝ) = (τ : ℝ) + (u : ℝ) := rfl
    change (u : ℝ) ≤ (g : ℝ) - (τ : ℝ)
    have htgR : (τ : ℝ) + (u : ℝ) ≤ (g : ℝ) := by
      rw [← htval]
      exact_mod_cast htg
    linarith
  have hsupLe : sSup A' ≤ g' := sSup_le hupperA'
  have hsA' : sSup A' ≤ m' := sSup_le fun u hu => (show u ≤ m' from hu.1)
  have hvBound : (τ : ℝ) + ((sSup A' : I) : ℝ) ≤ 1 := by
    have hsA'R : ((sSup A' : I) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hsA'
    linarith [hsA'R, hτm']
  have hcandidate : ∀ t ∈ A, t ≤
      (⟨(τ : ℝ) + ((sSup A' : I) : ℝ),
        add_nonneg τ.property.1 (sSup A').property.1, hvBound⟩ : I) := by
    intro t ht
    by_cases htτ : t ≤ τ
    · apply Subtype.coe_le_coe.mpr
      have hsNonneg : 0 ≤ ((sSup A' : I) : ℝ) := (sSup A').property.1
      change (t : ℝ) ≤ (τ : ℝ) + ((sSup A' : I) : ℝ)
      linarith [show (t : ℝ) ≤ (τ : ℝ) from by exact_mod_cast htτ]
    · have htτ' : τ ≤ t := le_of_not_ge htτ
      have hmem := hmap t htτ' ht.1 ht.2
      have hst : (⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast htτ'), by
          have := t.property.2
          have := τ.property.1
          linarith⟩ : I) ≤ sSup A' := le_sSup hmem
      have hstR : (t : ℝ) - (τ : ℝ) ≤ ((sSup A' : I) : ℝ) := by exact_mod_cast hst
      apply Subtype.coe_le_coe.mpr
      change (t : ℝ) ≤ (τ : ℝ) + ((sSup A' : I) : ℝ)
      linarith
  have hge : g ≤ ⟨(τ : ℝ) + ((sSup A' : I) : ℝ),
      add_nonneg τ.property.1 (sSup A').property.1, hvBound⟩ := by
    dsimp [g, excursionLeftBoundary, A]
    exact sSup_le (by
      intro t ht
      exact hcandidate t ht)
  have hv : (⟨(τ : ℝ) + ((sSup A' : I) : ℝ),
      add_nonneg τ.property.1 (sSup A').property.1, hvBound⟩ : I) ≤ g := by
    apply Subtype.coe_le_coe.mpr
    have hsupR : ((sSup A' : I) : ℝ) ≤ (g : ℝ) - (τ : ℝ) := by
      change (sSup A' : I) ≤ g'
      exact_mod_cast hsupLe
    change (τ : ℝ) + ((sSup A' : I) : ℝ) ≤ (g : ℝ)
    linarith
  /- This candidate is the translated supremum. -/
  /- apply sSup_le
    intro t ht
    by_cases htτ : t ≤ τ
    · apply Subtype.coe_le_coe.mpr
      have hsNonneg : 0 ≤ ((sSup A' : I) : ℝ) := (sSup A').property.1
      change (t : ℝ) ≤ (τ : ℝ) + ((sSup A' : I) : ℝ)
      linarith [show (t : ℝ) ≤ (τ : ℝ) from by exact_mod_cast htτ]
    · have htτ' : τ ≤ t := le_of_not_ge htτ
      have htmem : t ∈ A := by
        change t ≤ m ∧ f t < f m
        exact ht
      have hmem := hmap t htτ' ht.1 ht.2
      have hst : ⟨(t : ℝ) - (τ : ℝ), sub_nonneg.mpr (by exact_mod_cast htτ'), by
          have := t.property.2
          have := τ.property.1
          linarith⟩ ≤ sSup A' := le_sSup hmem
      have hstR : (t : ℝ) - (τ : ℝ) ≤ ((sSup A' : I) : ℝ) := by exact_mod_cast hst
      apply Subtype.coe_le_coe.mpr
      change (t : ℝ) ≤ (τ : ℝ) + ((sSup A' : I) : ℝ)
      linarith
      exact hcandidate t ht) -/
  apply Subtype.ext
  apply le_antisymm
  · exact hsupLe
  · apply Subtype.coe_le_coe.mpr
    have hgeR : (g : ℝ) ≤ (τ : ℝ) + ((sSup A' : I) : ℝ) := by exact_mod_cast hge
    change (g : ℝ) - (τ : ℝ) ≤ ((sSup A' : I) : ℝ)
    linarith

/-- A cut before the left boundary preserves the two excursion split durations. -/
theorem excursionSplitDurations_cyclicShift_iff {f F : C(I, ℝ)} {τ m : I}
    (hτg : τ ≤ excursionLeftBoundary f m) (hm1 : (m : ℝ) < 1)
    (hend : f 0 = f 1) (hF : ∀ t : I, F t = cyclicShiftUnitInterval f τ t)
    (hbelow : ({t : I | m ≤ t ∧ f t < f m}).Nonempty) :
    let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
      have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
      exact_mod_cast le_trans hτg hgM),
      by have := m.property.2; have := τ.property.1; linarith⟩
    ((m' : ℝ) - (excursionLeftBoundary F m' : ℝ) =
      (excursionRightBoundary F m' : ℝ) - (m' : ℝ)) ↔
      ((m : ℝ) - (excursionLeftBoundary f m : ℝ) =
        (excursionRightBoundary f m : ℝ) - (m : ℝ)) := by
  dsimp
  let m' : I := ⟨(m : ℝ) - (τ : ℝ), sub_nonneg.mpr (by
    have hgM : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
    exact_mod_cast le_trans hτg hgM),
    by have := m.property.2; have := τ.property.1; linarith⟩
  have hτm : τ ≤ m := le_trans hτg (excursionLeftBoundary_le f m)
  have hleft := excursionLeftBoundary_cyclicShift_eq hτg hm1 hF
  have hright := excursionRightBoundary_cyclicShift_eq hτm hm1 hend hF hbelow
  rw [hleft, hright]
  constructor <;> intro heq <;> dsimp [m'] at heq ⊢ <;> linarith
/-- Local minimality is invariant under adding a constant to a path. -/
theorem isLocalMin_add_const_iff (f : C(I, ℝ)) (x : ℝ) (m : I) :
    IsLocalMin (fun t : I => (f + ContinuousMap.const I x) t) m ↔
      IsLocalMin (fun t : I => f t) m := by
  constructor <;> intro h
  · change ∀ᶠ t : I in nhds m, f m + x ≤ f t + x at h
    change ∀ᶠ t : I in nhds m, f m ≤ f t
    filter_upwards [h] with t ht
    exact (add_le_add_iff_right x).mp ht
  · change ∀ᶠ t : I in nhds m, f m ≤ f t at h
    change ∀ᶠ t : I in nhds m, f m + x ≤ f t + x
    filter_upwards [h] with t ht
    exact (add_le_add_iff_right x).mpr ht
/-- The projected non-hit argument also excludes centered splits after an arbitrary
sample-dependent vertical translation of the bridge. -/
theorem ae_bridgePath_no_equal_split_at_minima_add_const {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (shift : Ω → ℝ)
    (hprops : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω))) :
    ∀ᵐ ω ∂P, ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I =>
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) t) m →
      ({t : I | t ≤ m ∧
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) t <
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m}).Nonempty →
      ({t : I | m ≤ t ∧
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) t <
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m}).Nonempty →
      (m : ℝ) - (excursionLeftBoundary
          (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m : ℝ) ≠
        (excursionRightBoundary
          (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m : ℝ) -
          (m : ℝ) := by
  have hnonhit := ae_all_rational_split_noise_nonhit_add_const hW hcont
  filter_upwards [hprops, hnonhit] with ω hpropsω hnonhitω
  intro m hm₀ hm₁ hmin hleft hright heq
  let f := LISPowerLaw.bridgePath W hcont ω
  obtain ⟨w, hpm, hmq, hqb, hbcR, hcr, hrd, hde, he1, hlen, hreflect,
    huniq, harg⟩ := exists_rationalSplitNoiseIndex_of_centeredSplit
      (f + ContinuousMap.const I (shift ω)) hpropsω m hm₀ hm₁ hmin hleft hright heq
  have hpq : (w.p : ℝ) < (w.q : ℝ) := lt_trans hpm hmq
  have hbc : w.gapLeft < w.gapFirstRight := by
    change (w.gapLeft : ℝ) < (w.gapFirstRight : ℝ)
    change (w.b : ℝ) < (w.c : ℝ)
    exact_mod_cast w.hbc
  have hcd : w.gapFirstRight ≤ w.gapSecondLeft := by
    change (w.gapFirstRight : ℝ) ≤ (w.gapSecondLeft : ℝ)
    change (w.c : ℝ) ≤ (w.d : ℝ)
    exact_mod_cast w.hcd
  have hde : w.gapSecondLeft < w.gapRight := by
    change (w.gapSecondLeft : ℝ) < (w.gapRight : ℝ)
    change (w.d : ℝ) < (w.e : ℝ)
    exact_mod_cast w.hde
  have hmB : (m : ℝ) ≤ (w.gapLeft : ℝ) := by
    change (m : ℝ) ≤ (w.b : ℝ)
    exact le_of_lt (lt_trans hmq hqb)
  have hargRaw : affineIntervalFirstArgmin f w.leftPoint w.rightPoint = m := by
    have h := affineIntervalFirstArgmin_add_const f (shift ω) w.leftPoint w.rightPoint
    rw [harg] at h
    exact h.symm
  have hresarg := rationalSplitNoiseIndex_residual_argmin_eq W hcont w ω hpq hargRaw
  have hresbound : (noiseIntervalArgmin w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) : ℝ) ≤ (w.gapLeft : ℝ) := by
    rw [hresarg]
    exact hmB
  have hboundaryRaw := rationalLeftBoundary_residual_eq_bridge W hcont hbc hcd hde ω m hmB
  have hnoiseBoundary : noiseLeftBoundary w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) =
      (excursionLeftBoundary
        (f + ContinuousMap.const I (shift ω)) m : ℝ) := by
    dsimp [noiseLeftBoundary]
    rw [hresarg]
    simpa [f, excursionLeftBoundary_add_const] using hboundaryRaw
  have hexpr : 2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) : ℝ) -
      noiseLeftBoundary w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) =
      (excursionRightBoundary
        (f + ContinuousMap.const I (shift ω)) m : ℝ) := by
    rw [hresarg, hnoiseBoundary]
    exact hreflect
  have hcR : (w.gapFirstRight : ℝ) ≤
      (excursionRightBoundary
        (f + ContinuousMap.const I (shift ω)) m : ℝ) := by
    change (w.c : ℝ) ≤ _
    exact le_of_lt hcr
  have hRd : (excursionRightBoundary
        (f + ContinuousMap.const I (shift ω)) m : ℝ) ≤
      (w.gapSecondLeft : ℝ) := by
    change _ ≤ (w.d : ℝ)
    exact le_of_lt hrd
  have hnot := hnonhitω w (shift ω) hresbound
  have hnohit : (f + ContinuousMap.const I (shift ω))
        (noiseReflectedPoint w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) ≠
      (f + ContinuousMap.const I (shift ω))
        (noiseIntervalArgmin w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) := by
    apply hnot
    · rw [hexpr]
      exact (excursionRightBoundary
        (f + ContinuousMap.const I (shift ω)) m).property.1
    · rw [hexpr]
      exact (excursionRightBoundary
        (f + ContinuousMap.const I (shift ω)) m).property.2
    · rw [hexpr]
      exact hcR
    · rw [hexpr]
      exact hRd
  have hleftRaw : ({t : I | t ≤ m ∧ f t < f m}).Nonempty := by
    rcases hleft with ⟨t, htm, hlt⟩
    exact ⟨t, htm, by simpa [f, add_apply, ContinuousMap.const_apply,
      add_lt_add_iff_right] using hlt⟩
  have hrightRaw : ({t : I | m ≤ t ∧ f t < f m}).Nonempty := by
    rcases hright with ⟨t, htm, hlt⟩
    exact ⟨t, htm, by simpa [f, add_apply, ContinuousMap.const_apply,
      add_lt_add_iff_right] using hlt⟩
  have hminRaw : IsLocalMin (fun t : I => f t) m :=
    (isLocalMin_add_const_iff f (shift ω) m).mp hmin
  have heqRaw : (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
      (excursionRightBoundary f m : ℝ) - (m : ℝ) := by
    simpa [f, excursionLeftBoundary_add_const, excursionRightBoundary_add_const] using heq
  have hnohitRaw : f
        (noiseReflectedPoint w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) ≠
      f (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω)) := by
    intro hval
    apply hnohit
    have hval' : f
          (noiseReflectedPoint w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) + shift ω =
        f (noiseIntervalArgmin w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) + shift ω := congrArg (fun y : ℝ => y + shift ω) hval
    simpa [f, add_apply, ContinuousMap.const_apply] using hval'
  exact rationalSplitNoiseIndex_rules_out_equal_split W hcont ω w m hpq hmq hargRaw
    hleftRaw hrightRaw hminRaw heqRaw hnohitRaw

/-- Endpoint-drop minima are a special case of the stronger bridge no-centered-split result. -/
theorem ae_bridgePath_no_equal_split_at_drop_minima_add_const {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (shift : Ω → ℝ)
    (hprops : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω))) :
    ∀ᵐ ω ∂P, ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I =>
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) t) m →
      ({t : I | t ≤ m ∧
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) t <
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m}).Nonempty →
      ({t : I | m ≤ t ∧
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) t <
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m}).Nonempty →
      (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) 1 <
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m →
      (m : ℝ) - (excursionLeftBoundary
          (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m : ℝ) ≠
        (excursionRightBoundary
          (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I (shift ω)) m : ℝ) -
          (m : ℝ) := by
  filter_upwards [ae_bridgePath_no_equal_split_at_minima_add_const hW hcont shift hprops]
    with ω hsplit
  intro m hm₀ hm₁ hmin hleft hright _hend heq
  exact hsplit m hm₀ hm₁ hmin hleft hright heq



end LISPowerLaw.Proofs.ExcursionRegularity

end
