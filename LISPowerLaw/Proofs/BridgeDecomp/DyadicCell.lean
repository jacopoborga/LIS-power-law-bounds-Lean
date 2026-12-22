module

public import LISPowerLaw.Proofs.BridgeDecomp.FirstHitDensity
public import LISPowerLaw.Proofs.BridgeDecomp.StoppingAdapted

/-! Relate a dyadic first-hit fiber to its normalized preterminal path cell. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- A continuous path restricted to a preterminal interval and rescaled to unit time. -/
noncomputable def normalizedPreterminalPath (f : C(I, ℝ)) (s : ℝ≥0) (hs : s ≤ 1) :
    C(I, ℝ) := f.comp (preterminalTimeMap s hs)

/-- A hit in the normalized preterminal path is exactly a hit by the preterminal time. -/
theorem exists_hit_normalizedPreterminalPath_iff (f : C(I, ℝ)) (s : ℝ≥0)
    (hs : s ≤ 1) (hspos : 0 < s) (y : ℝ) :
    {u : I | normalizedPreterminalPath f s hs u ≤ -y}.Nonempty ↔
      ∃ t : I, (t : ℝ) ≤ (s : ℝ) ∧ f t ≤ -y := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hspos
  constructor
  · rintro ⟨u, hu⟩
    let t := preterminalTimeMap s hs u
    refine ⟨t, ?_, ?_⟩
    · change (s : ℝ) * (u : ℝ) ≤ (s : ℝ)
      nlinarith [u.property.2]
    · simpa [normalizedPreterminalPath, t] using hu
  · rintro ⟨t, ht, hft⟩
    let u : I := ⟨(t : ℝ) / (s : ℝ),
      ⟨div_nonneg t.property.1 hsR.le, (div_le_one hsR).2 ht⟩⟩
    refine ⟨u, ?_⟩
    have htime : preterminalTimeMap s hs u = t := by
      apply Subtype.ext
      change (s : ℝ) * ((t : ℝ) / (s : ℝ)) = (t : ℝ)
      field_simp [hsR.ne']
    simpa [normalizedPreterminalPath, u, htime] using hft

/-- A hit in a relative prefix of a normalized preterminal path corresponds to a hit by the
product of the two time scales. -/
theorem exists_hit_normalizedPreterminalPath_prefix_iff (f : C(I, ℝ))
    (s a : ℝ≥0) (hs : s ≤ 1) (ha : a ≤ 1) (hspos : 0 < s) (hapos : 0 < a)
    (y : ℝ) :
    {u : I | normalizedPreterminalPath f s hs (preterminalTimeMap a ha u) ≤ -y}.Nonempty ↔
      ∃ t : I, (t : ℝ) ≤ ((s * a : ℝ≥0) : ℝ) ∧ f t ≤ -y := by
  have hsa : s * a ≤ 1 := by
    calc
      s * a ≤ s * 1 := mul_le_mul_of_nonneg_left ha (NNReal.coe_nonneg s)
      _ = s := by simp
      _ ≤ 1 := hs
  have hcomp : normalizedPreterminalPath (normalizedPreterminalPath f s hs) a ha =
      normalizedPreterminalPath f (s * a) hsa := by
    ext u
    apply congrArg f
    apply Subtype.ext
    change (s : ℝ) * ((a : ℝ) * (u : ℝ)) =
      ((s * a : ℝ≥0) : ℝ) * (u : ℝ)
    rw [NNReal.coe_mul]
    ring
  have hsa_pos : 0 < s * a := mul_pos hspos hapos
  change {u : I | normalizedPreterminalPath
    (normalizedPreterminalPath f s hs) a ha u ≤ -y}.Nonempty ↔ _
  rw [hcomp]
  exact exists_hit_normalizedPreterminalPath_iff f (s * a) hsa hsa_pos y

/-- The normalized first-hit cell agrees with the full-path crossing between the corresponding
preterminal grid times. -/
theorem mem_preterminalFirstHitCell_iff_crossing {f : C(I, ℝ)}
    (s a : ℝ≥0) (hs : s ≤ 1) (ha : a ≤ 1) (hspos : 0 < s) (hapos : 0 < a)
    (ha1 : a < 1) (y : ℝ) :
    normalizedPreterminalPath f s hs ∈
        preterminalFirstHitCell
          ⟨(a : ℝ), ⟨NNReal.coe_nonneg a, by exact_mod_cast ha⟩⟩ y ↔
      (¬ ∃ t : I, (t : ℝ) ≤ ((s * a : ℝ≥0) : ℝ) ∧ f t ≤ -y) ∧
        ∃ t : I, (t : ℝ) ≤ (s : ℝ) ∧ f t ≤ -y := by
  let r : I := ⟨(a : ℝ), ⟨NNReal.coe_nonneg a, by exact_mod_cast ha⟩⟩
  have hr1 : (r : ℝ) < 1 := by simpa [r] using ha1
  have hcurrent := exists_hit_normalizedPreterminalPath_iff f s hs hspos y
  have hprefix := exists_hit_normalizedPreterminalPath_prefix_iff f s a hs ha hspos hapos y
  have hrelative := exists_hit_normalizedPreterminalPath_iff
    (normalizedPreterminalPath f s hs) a ha hapos y
  have hhitScale : (∃ t : I, (t : ℝ) ≤ (a : ℝ) ∧
      normalizedPreterminalPath f s hs t ≤ -y) ↔
      ∃ t : I, (t : ℝ) ≤ ((s * a : ℝ≥0) : ℝ) ∧ f t ≤ -y :=
    hrelative.symm.trans hprefix
  have hnoRelative : (∀ t : I, t ≤ r →
      -y < normalizedPreterminalPath f s hs t) ↔
      ¬ ∃ t : I, (t : ℝ) ≤ (a : ℝ) ∧
        normalizedPreterminalPath f s hs t ≤ -y := by
    constructor
    · intro h ⟨t, htr, hty⟩
      exact (not_le_of_gt (h t (by exact_mod_cast htr)) hty)
    · intro h t htr
      by_contra hnot
      exact (h ⟨t, by exact_mod_cast htr, le_of_not_gt hnot⟩).elim
  have hno : (∀ t : I, t ≤ r → -y < normalizedPreterminalPath f s hs t) ↔
      ¬ ∃ t : I, (t : ℝ) ≤ ((s * a : ℝ≥0) : ℝ) ∧ f t ≤ -y :=
    hnoRelative.trans (not_congr hhitScale)
  have hcell := mem_preterminalFirstHitCell_iff hr1 y
    (normalizedPreterminalPath f s hs)
  rw [hcell, hno]
  constructor
  · rintro ⟨hno', hhit⟩
    exact ⟨hno', hcurrent.mp hhit⟩
  · rintro ⟨hno', hhit⟩
    exact ⟨hno', hcurrent.mpr hhit⟩

/-- An interior dyadic first-hit fiber is the corresponding first-hit cell of the normalized
preterminal path. -/
theorem dyadicFwdHitIndexNat_fiber_iff_preterminalFirstHitCell {n k : ℕ} {y : ℝ}
    {f : C(I, ℝ)} (hk1 : 1 < k) (hk : k < 2 ^ n) :
    let s := dyadicGridTimeNN n k
    let a : ℝ≥0 := ((k - 1 : ℕ) : ℝ≥0) / (k : ℝ≥0)
    let r : I := ⟨(a : ℝ), ⟨NNReal.coe_nonneg a,
      by
        have hlt : a < 1 := by
          apply NNReal.coe_lt_coe.mp
          change ((k - 1 : ℕ) : ℝ) / (k : ℝ) < 1
          have hkR : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
          rw [div_lt_one hkR]
          exact_mod_cast (Nat.sub_lt (by omega) (by omega) : k - 1 < k)
        exact NNReal.coe_le_coe.mpr hlt.le⟩⟩
    dyadicFwdHitIndexNat n y f = k ↔
      normalizedPreterminalPath f s (dyadicGridTimeNN_le_one (Nat.le_of_lt hk)) ∈
        preterminalFirstHitCell r y := by
  dsimp only
  let s := dyadicGridTimeNN n k
  let a : ℝ≥0 := ((k - 1 : ℕ) : ℝ≥0) / (k : ℝ≥0)
  have hk0 : 0 < k := by omega
  have hkm1 : 0 < k - 1 := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have ha0 : 0 < a := by
    apply NNReal.coe_pos.mp
    change 0 < ((k - 1 : ℕ) : ℝ) / (k : ℝ)
    exact div_pos (by exact_mod_cast hkm1) hkR
  have ha1 : a < 1 := by
    apply NNReal.coe_lt_coe.mp
    change ((k - 1 : ℕ) : ℝ) / (k : ℝ) < 1
    rw [div_lt_one hkR]
    exact_mod_cast (Nat.sub_lt (by omega) (by omega) : k - 1 < k)
  have hprod : s * a = dyadicGridTimeNN n (k - 1) := by
    apply NNReal.coe_injective
    change (s : ℝ) * (a : ℝ) =
      (dyadicGridTimeNN n (k - 1) : ℝ)
    simp [s, a, dyadicGridTimeNN, NNReal.coe_div]
    field_simp [ne_of_gt hkR]
  have hs : s ≤ 1 := dyadicGridTimeNN_le_one (Nat.le_of_lt hk)
  have hspos : 0 < s := by
    apply NNReal.coe_pos.mp
    change 0 < (k : ℝ) / (2 : ℝ) ^ n
    positivity
  have ha : a ≤ 1 := le_of_lt ha1
  have hcell := mem_preterminalFirstHitCell_iff_crossing
    (f := f) s a hs ha hspos ha0 ha1 y
  rw [hprod] at hcell
  have htime : (s : ℝ) = (dyadicGridPoint n k (Nat.le_of_lt hk) : ℝ) := by
    simp [s, dyadicGridTimeNN, dyadicGridPoint, NNReal.coe_div]
  have htimePrev : (dyadicGridTimeNN n (k - 1) : ℝ) =
      (dyadicGridPoint n (k - 1) (Nat.le_of_lt (by omega)) : ℝ) := by
    simp only [dyadicGridTimeNN, dyadicGridPoint, NNReal.coe_div, Subtype.coe_mk]
    norm_cast
  rw [htime, htimePrev] at hcell
  have hcross := dyadicFwdHitIndexNat_fiber_iff_gridCrossing
    (y := y) (f := f) hk
  have hkne : k ≠ 0 := by omega
  have hcross' : dyadicFwdHitIndexNat n y f = k ↔
      (¬ ∃ t : I, t ≤ dyadicGridPoint n (k - 1) (Nat.le_of_lt (by omega)) ∧
        f t ≤ -y) ∧
      ∃ t : I, t ≤ dyadicGridPoint n k (Nat.le_of_lt hk) ∧ f t ≤ -y := by
    exact hcross.trans ((and_congr Iff.rfl (or_iff_right hkne)).trans and_comm)
  exact hcross'.trans hcell.symm

/-- The first positive dyadic fiber uses the initial point as its previous-time boundary. -/
theorem dyadicFwdHitIndexNat_one_fiber_iff_preterminalFirstHitCell
    {n : ℕ} {y : ℝ} {f : C(I, ℝ)} (hk : 1 < 2 ^ n) :
    dyadicFwdHitIndexNat n y f = 1 ↔
      normalizedPreterminalPath f (dyadicGridTimeNN n 1)
        (dyadicGridTimeNN_le_one (by omega)) ∈ preterminalFirstHitCell 0 y := by
  let s : ℝ≥0 := dyadicGridTimeNN n 1
  have hs : s ≤ 1 := dyadicGridTimeNN_le_one (by omega)
  have hspos : 0 < s := by
    apply NNReal.coe_pos.mp
    simp [s, dyadicGridTimeNN]
  let p := normalizedPreterminalPath f s hs
  have hp0 : p 0 = f 0 := by
    simp [p, normalizedPreterminalPath, preterminalTimeMap]
  have hno : (∀ t : I, t ≤ (0 : I) → -y < p t) ↔ -y < f 0 := by
    constructor
    · intro h
      simpa [hp0] using h 0 le_rfl
    · intro h t ht
      have ht0 : t = 0 := le_antisymm ht t.property.1
      subst t
      simpa [hp0] using h
  have hcell := mem_preterminalFirstHitCell_iff
    (r := (0 : I)) (by norm_num) y p
  have hcurrent := exists_hit_normalizedPreterminalPath_iff f s hs hspos y
  have hgridtime : (s : ℝ) = (dyadicGridPoint n 1 (by omega) : ℝ) := by
    simp [s, dyadicGridTimeNN, dyadicGridPoint]
  have hprev : (∃ t : I, t ≤ dyadicGridPoint n 0 (by omega) ∧ f t ≤ -y) ↔
      f 0 ≤ -y := by
    constructor
    · rintro ⟨t, ht, hty⟩
      have ht0 : t = 0 := by
        apply Subtype.ext
        have htR : (t : ℝ) ≤ 0 := by
          change (t : ℝ) ≤ (dyadicGridPoint n 0 (by omega) : ℝ) at ht
          simpa [dyadicGridPoint] using ht
        exact le_antisymm htR t.property.1
      simpa [ht0] using hty
    · intro h
      exact ⟨0, by simp [dyadicGridPoint], h⟩
  have hcross := dyadicFwdHitIndexNat_fiber_iff_gridCrossing
    (n := n) (k := 1) (y := y) (f := f) (by omega)
  have hcross' : dyadicFwdHitIndexNat n y f = 1 ↔
      (∃ t : I, t ≤ dyadicGridPoint n 1 (by omega) ∧ f t ≤ -y) ∧
        -y < f 0 := by
    simpa [hprev, and_comm] using hcross
  have hcur : {u : I | p u ≤ -y}.Nonempty ↔
      ∃ t : I, t ≤ dyadicGridPoint n 1 (by omega) ∧ f t ≤ -y := by
    simpa [hgridtime] using hcurrent
  have hcell' : p ∈ preterminalFirstHitCell 0 y ↔
      (∃ t : I, t ≤ dyadicGridPoint n 1 (by omega) ∧ f t ≤ -y) ∧ -y < f 0 := by
    rw [hcell, hno]
    constructor
    · rintro ⟨hstart, hhit⟩
      exact ⟨hcur.mp hhit, hstart⟩
    · rintro ⟨hhit, hstart⟩
      exact ⟨hstart, hcur.mpr hhit⟩
  exact hcross'.trans hcell'.symm

end LISPowerLaw.Proofs.BridgeDecomp

end
