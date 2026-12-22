module

public import LISPowerLaw.Proofs.BridgeDecomp.Defs

/-! Measure-level infrastructure for the two-sided bridge decomposition. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp
/-- A nonempty closed sublevel set attains the first-hit time defined by `sInf`. -/
theorem fwdHit_spec {f : C(I, ℝ)} {y : ℝ}
    (hHit : {t : I | f t ≤ -y}.Nonempty) : f (fwdHit f y) ≤ -y := by
  exact IsClosed.sInf_mem hHit (isClosed_le f.continuous continuous_const)

/-- Every point below the level lies at or after the first hit. -/
theorem fwdHit_le_of_mem {f : C(I, ℝ)} {y : ℝ} {t : I}
    (ht : f t ≤ -y) : fwdHit f y ≤ t :=
  sInf_le (show t ∈ {u : I | f u ≤ -y} from ht)

/-- If a path starts strictly above the barrier and reaches its sublevel, its first sublevel
time is attained at the barrier. -/
theorem fwdHit_eq_level {f : C(I, ℝ)} {y : ℝ}
    (hHit : {t : I | f t ≤ -y}.Nonempty) (hstart : -y < f 0) :
    f (fwdHit f y) = -y := by
  have hle := fwdHit_spec hHit
  by_contra hne
  have hlt : f (fwdHit f y) < -y := lt_of_le_of_ne hle hne
  have hlevel : -y ∈ Set.Icc (f (fwdHit f y)) (f 0) := ⟨hlt.le, hstart.le⟩
  have hIVT := intermediate_value_Icc'
    (show (0 : I) ≤ fwdHit f y by exact bot_le) f.continuous.continuousOn
  have himage : -y ∈ f '' Set.Icc (0 : I) (fwdHit f y) := hIVT hlevel
  obtain ⟨t, ht, hft⟩ := himage
  have hτt : fwdHit f y ≤ t := fwdHit_le_of_mem (by rw [hft])
  have hne_t : t ≠ fwdHit f y := by
    intro h
    subst t
    exact hne hft
  have htt : t < fwdHit f y := lt_of_le_of_ne ht.2 hne_t
  exact (not_lt_of_ge hτt) htt

/-- A nonempty closed sublevel set attains the last-hit time defined by `sSup`. -/
theorem bwdHit_spec {f : C(I, ℝ)} {y : ℝ}
    (hHit : {t : I | f t ≤ -y}.Nonempty) : f (bwdHit f y) ≤ -y := by
  exact IsClosed.sSup_mem hHit (isClosed_le f.continuous continuous_const)

/-- Every point below the level lies at or before the last hit. -/
theorem le_bwdHit_of_mem {f : C(I, ℝ)} {y : ℝ} {t : I}
    (ht : f t ≤ -y) : t ≤ bwdHit f y :=
  le_sSup (show t ∈ {u : I | f u ≤ -y} from ht)
/-- The first and last hits are distinct exactly when the sublevel is reached at two ordered
times. -/
theorem fwdHit_lt_bwdHit_iff_two_hits {f : C(I, ℝ)} {y : ℝ} :
    fwdHit f y < bwdHit f y ↔
      ∃ t₁ t₂ : I, f t₁ ≤ -y ∧ f t₂ ≤ -y ∧ t₁ < t₂ := by
  constructor
  · intro h
    have hHit : {t : I | f t ≤ -y}.Nonempty := by
      by_contra hEmpty
      have hempty : {t : I | f t ≤ -y} = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
      have htop : fwdHit f y = 1 := by
        simp only [fwdHit, hempty, sInf_empty]
        apply Subtype.ext
        rfl
      have hbot : bwdHit f y = 0 := by
        change sSup {t : I | f t ≤ -y} = 0
        rw [hempty]
        have h₁ : IsLUB (∅ : Set I) (sSup (∅ : Set I)) := isLUB_sSup ∅
        have h₂ : IsLUB (∅ : Set I) (⊥ : I) := isLUB_empty
        rw [h₁.unique h₂]
        exact bot_eq_zero
      rw [htop, hbot] at h
      have h01 : (0 : I) < 1 := by norm_num
      exact (not_lt_of_ge (le_of_lt h01)) h
    exact ⟨fwdHit f y, bwdHit f y, fwdHit_spec hHit, bwdHit_spec hHit, h⟩
  · rintro ⟨t₁, t₂, ht₁, ht₂, htimes⟩
    exact (fwdHit_le_of_mem ht₁).trans_lt (htimes.trans_le (le_bwdHit_of_mem ht₂))

/-- Before the terminal time, `fwdHit ≤ a` means that the path reaches the sublevel by `a`. -/
theorem fwdHit_le_iff_exists_of_lt_one {f : C(I, ℝ)} {y : ℝ} {a : I}
    (ha : (a : ℝ) < 1) :
    fwdHit f y ≤ a ↔ ∃ t : I, t ≤ a ∧ f t ≤ -y := by
  constructor
  · intro hfa
    have hHit : {t : I | f t ≤ -y}.Nonempty := by
      by_contra hEmpty
      have hempty : {t : I | f t ≤ -y} = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
      have htop : fwdHit f y = 1 := by
        simp only [fwdHit, hempty, sInf_empty]
        apply Subtype.ext
        rfl
      rw [htop] at hfa
      exact (not_le_of_gt ha) hfa
    exact ⟨fwdHit f y, hfa, fwdHit_spec hHit⟩
  · rintro ⟨t, hta, hty⟩
    exact (fwdHit_le_of_mem hty).trans hta

/-- The first sublevel hitting time is measurable as a function of a continuous path. -/
theorem measurable_fwdHit (y : ℝ) : Measurable (fun f : C(I, ℝ) => fwdHit f y) := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : (a : ℝ) = 1
  · have htop : a = 1 := Subtype.ext ha
    rw [htop]
    have hone : (1 : I) = ⊤ := by
      apply Subtype.ext
      rfl
    have hpre : (fun f : C(I, ℝ) => fwdHit f y) ⁻¹' Set.Iic (1 : I) = Set.univ := by
      ext f
      simp [hone]
    rw [hpre]
    exact MeasurableSet.univ
  · have hlt : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 ha
    have hpre : (fun f : C(I, ℝ) => fwdHit f y) ⁻¹' Set.Iic a =
        {f : C(I, ℝ) | ∃ t : I, t ≤ a ∧ f t ≤ -y} := by
      ext f
      exact fwdHit_le_iff_exists_of_lt_one hlt
    have hcompactIic : IsCompact (Set.Iic a : Set I) := by
      rw [← Set.Icc_bot]
      exact isCompact_Icc
    have hcompact : CompactSpace (Set.Iic a) :=
      isCompact_iff_compactSpace.mp hcompactIic
    have hclosed : IsClosed {q : C(I, ℝ) × Set.Iic a | q.1 q.2 ≤ -y} := by
      refine isClosed_le ?_ continuous_const
      exact continuous_eval.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    have hproj := isClosedMap_fst_of_compactSpace
      (X := C(I, ℝ)) (Y := Set.Iic a) _ hclosed
    rw [hpre]
    have hset : {f : C(I, ℝ) | ∃ t : I, t ≤ a ∧ f t ≤ -y} =
        Prod.fst '' {q : C(I, ℝ) × Set.Iic a | q.1 q.2 ≤ -y} := by
      ext f
      simp
    rw [hset]
    exact hproj.measurableSet

/-- Time reversal on the unit interval. -/
noncomputable def reversePoint : C(I, I) :=
  ⟨fun t => ⟨1 - (t : ℝ), by
      constructor
      · change 0 ≤ 1 - (t : ℝ)
        linarith [t.2.2]
      · change 1 - (t : ℝ) ≤ 1
        linarith [t.2.1]⟩,
    Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) (by
      intro t
      constructor
      · change 0 ≤ 1 - (t : ℝ)
        linarith [t.2.2]
      · change 1 - (t : ℝ) ≤ 1
        linarith [t.2.1])⟩

theorem reversePoint_involutive (t : I) : reversePoint (reversePoint t) = t := by
  apply Subtype.ext
  simp [reversePoint]

/-- Time reversal of a continuous path on the unit interval. -/
noncomputable def reversePath (f : C(I, ℝ)) : C(I, ℝ) := f.comp reversePoint

/-- Reversing time exchanges the last hit with the first hit of the reversed path. -/
theorem bwdHit_eq_reverse_fwdHit {f : C(I, ℝ)} {y : ℝ} :
    bwdHit f y = reversePoint (fwdHit (reversePath f) y) := by
  let g := reversePath f
  let S : Set I := {t | f t ≤ -y}
  let T : Set I := {t | g t ≤ -y}
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := by
      obtain ⟨t, ht⟩ := hS
      change f t ≤ -y at ht
      refine ⟨reversePoint t, ?_⟩
      change g (reversePoint t) ≤ -y
      change f (reversePoint (reversePoint t)) ≤ -y
      simpa [reversePoint_involutive] using ht
    have hBmem : bwdHit f y ∈ S :=
      IsClosed.sSup_mem hS (isClosed_le f.continuous continuous_const)
    have hFmem : fwdHit g y ∈ T :=
      IsClosed.sInf_mem hT (isClosed_le g.continuous continuous_const)
    change f (bwdHit f y) ≤ -y at hBmem
    change g (fwdHit g y) ≤ -y at hFmem
    have hle : bwdHit f y ≤ reversePoint (fwdHit g y) := by
      have h := sInf_le (show reversePoint (bwdHit f y) ∈ T by
        change g (reversePoint (bwdHit f y)) ≤ -y
        change f (reversePoint (reversePoint (bwdHit f y))) ≤ -y
        simpa [reversePoint_involutive] using hBmem)
      have hreal : (fwdHit g y : ℝ) ≤ 1 - (bwdHit f y : ℝ) := by
        change (fwdHit g y : ℝ) ≤ (reversePoint (bwdHit f y) : ℝ) at h
        simpa [reversePoint] using h
      change (bwdHit f y : ℝ) ≤ 1 - (fwdHit g y : ℝ)
      have hreal' : (bwdHit f y : ℝ) ≤ 1 - (fwdHit g y : ℝ) := by linarith
      exact_mod_cast hreal'
    have hge : reversePoint (fwdHit g y) ≤ bwdHit f y := by
      have h := le_sSup (show reversePoint (fwdHit g y) ∈ S by
        change f (reversePoint (fwdHit g y)) ≤ -y
        change g (fwdHit g y) ≤ -y
        exact hFmem)
      exact h
    exact le_antisymm hle hge
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hTempty : T = ∅ := by
      ext t
      constructor
      · intro ht
        change g t ≤ -y at ht
        have hrev : reversePoint t ∈ S := by
          change f (reversePoint t) ≤ -y
          exact ht
        rw [hempty] at hrev
        exact hrev
      · simp
    have hB : bwdHit f y = 0 := by
      change sSup S = (0 : I)
      rw [hempty]
      have h₁ : IsLUB (∅ : Set I) (sSup (∅ : Set I)) := isLUB_sSup ∅
      have h₂ : IsLUB (∅ : Set I) (⊥ : I) := isLUB_empty
      rw [h₁.unique h₂]
      exact bot_eq_zero
    have hF : fwdHit g y = 1 := by
      change sInf T = (1 : I)
      rw [hTempty]
      have h₁ : IsGLB (∅ : Set I) (sInf (∅ : Set I)) := isGLB_sInf ∅
      have h₂ : IsGLB (∅ : Set I) (⊤ : I) := isGLB_empty
      rw [h₁.unique h₂]
      apply Subtype.ext
      rfl
    rw [hB, hF]
    apply Subtype.ext
    simp [reversePoint]

/-- If a path ends strictly above the barrier and reaches its sublevel, its last sublevel
time is attained at the barrier. -/
theorem bwdHit_eq_level {f : C(I, ℝ)} {y : ℝ}
    (hHit : {t : I | f t ≤ -y}.Nonempty) (hend : -y < f 1) :
    f (bwdHit f y) = -y := by
  rw [bwdHit_eq_reverse_fwdHit]
  have hHitRev : {t : I | reversePath f t ≤ -y}.Nonempty := by
    obtain ⟨t, ht⟩ := hHit
    refine ⟨reversePoint t, ?_⟩
    change f (reversePoint (reversePoint t)) ≤ -y
    simpa [reversePoint_involutive] using ht
  have hstart : -y < reversePath f 0 := by
    simpa [reversePath, reversePoint] using hend
  have hlevel := fwdHit_eq_level hHitRev hstart
  change f (reversePoint (fwdHit (reversePath f) y)) = -y
  exact hlevel
/-- A nonempty middle interval makes the normalized middle piece continuous. -/
theorem continuous_midPiece_of_fwdHit_lt_bwdHit {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y) : Continuous (midPiece f y) := by
  let τ : I → I := fun u => Set.projIcc 0 1 zero_le_one
    ((1 - (u : ℝ)) * (fwdHit f y : ℝ) + (u : ℝ) * (bwdHit f y : ℝ))
  have hτ : Continuous τ := by
    apply continuous_projIcc.comp
    exact (continuous_const.sub continuous_subtypeVal).mul continuous_const |>.add
      (continuous_subtypeVal.mul continuous_const)
  have hnum : Continuous (fun u : I => f (τ u) + y) :=
    (f.continuous.comp hτ).add continuous_const
  have hgapR : (fwdHit f y : ℝ) < (bwdHit f y : ℝ) := hgap
  have hden : 0 < Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) :=
    Real.sqrt_pos.2 (sub_pos.mpr hgapR)
  have hdencont : Continuous (fun _ : I => Real.sqrt
      ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) := continuous_const
  change Continuous (fun u : I => (f (τ u) + y) /
    Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)))
  exact hnum.div hdencont (fun _ => ne_of_gt hden)
/-- The stopped forward piece is continuous in its time parameter. -/
theorem continuous_fwdPiece (f : C(I, ℝ)) (y : ℝ) :
    Continuous (fwdPiece f y) := by
  let τ : ℝ≥0 → I := fun s => Set.projIcc 0 1 zero_le_one
    (min (s : ℝ) (fwdHit f y : ℝ))
  have hτ : Continuous τ := by
    apply continuous_projIcc.comp
    exact (NNReal.continuous_coe.comp continuous_id).min
      (continuous_const : Continuous fun _ : ℝ≥0 => (fwdHit f y : ℝ))
  change Continuous (fun s : ℝ≥0 => f (τ s))
  exact f.continuous.comp hτ

/-- The stopped backward piece is continuous in its time parameter. -/
theorem continuous_bwdPiece (f : C(I, ℝ)) (y : ℝ) :
    Continuous (bwdPiece f y) := by
  let τ : ℝ≥0 → I := fun s => Set.projIcc 0 1 zero_le_one
    (max (1 - (s : ℝ)) (bwdHit f y : ℝ))
  have hτ : Continuous τ := by
    apply continuous_projIcc.comp
    exact ((continuous_const : Continuous fun _ : ℝ≥0 => (1 : ℝ)).sub
      (NNReal.continuous_coe.comp continuous_id)).max
      (continuous_const : Continuous fun _ : ℝ≥0 => (bwdHit f y : ℝ))
  change Continuous (fun s : ℝ≥0 => f (τ s))
  exact f.continuous.comp hτ

/-- Once the forward stopping time has passed, the forward piece stays at the barrier. -/
theorem fwdPiece_eq_level_of_hit_le {f : C(I, ℝ)} {y : ℝ} {s : ℝ≥0}
    (hHit : {t : I | f t ≤ -y}.Nonempty) (hstart : -y < f 0)
    (hτ : (fwdHit f y : ℝ) ≤ (s : ℝ)) : fwdPiece f y s = -y := by
  change f (Set.projIcc 0 1 zero_le_one (min (s : ℝ) (fwdHit f y : ℝ))) = -y
  rw [min_eq_right hτ]
  rw [Set.projIcc_of_mem zero_le_one (fwdHit f y).property]
  exact fwdHit_eq_level hHit hstart
/-- Time reversal is measurable on the continuous-path space. -/
theorem measurable_reversePath : Measurable (fun f : C(I, ℝ) => reversePath f) := by
  let raw : C(I, ℝ) → I → ℝ := fun f t => f (reversePoint t)
  have hraw : Measurable raw := by
    apply measurable_pi_iff.mpr
    intro t
    exact (continuous_eval_const (reversePoint t)).measurable
  have hcont (f : C(I, ℝ)) : Continuous (raw f) :=
    f.continuous.comp reversePoint.continuous
  let T : Set (I → ℝ) := {g | Continuous g}
  let XT : C(I, ℝ) → {g : I → ℝ // g ∈ T} := fun f => ⟨raw f, hcont f⟩
  have hXT : Measurable XT := hraw.subtype_mk (h := hcont)
  let e : C(I, ℝ) ≃ᵐ {g : I → ℝ // g ∈ T} :=
    MeasurableEquiv.continuousMapToFun I ℝ
  have heq : (fun f : C(I, ℝ) => e.symm (XT f)) = fun f => reversePath f := by
    funext f
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← heq]
  exact e.symm.measurable.comp hXT

/-- The last sublevel hitting time is measurable as a function of a continuous path. -/
theorem measurable_bwdHit (y : ℝ) : Measurable (fun f : C(I, ℝ) => bwdHit f y) := by
  have hfirst : Measurable (fun f : C(I, ℝ) => fwdHit (reversePath f) y) :=
    (measurable_fwdHit y).comp measurable_reversePath
  have hrev : Measurable (fun f : C(I, ℝ) => reversePoint (fwdHit (reversePath f) y)) :=
    reversePoint.continuous.measurable.comp hfirst
  have heq : (fun f : C(I, ℝ) => bwdHit f y) =
      fun f => reversePoint (fwdHit (reversePath f) y) := by
    funext f
    exact bwdHit_eq_reverse_fwdHit
  rw [heq]
  exact hrev

/-- Each stopped forward-path coordinate is measurable in the underlying path. -/
theorem measurable_fwdPiece (y : ℝ) :
    Measurable (fun f : C(I, ℝ) => fwdPiece f y) := by
  apply measurable_pi_iff.mpr
  intro s
  let τ : C(I, ℝ) → I := fun f =>
    Set.projIcc 0 1 zero_le_one (min (s : ℝ) (fwdHit f y))
  have hhitReal : Measurable (fun f : C(I, ℝ) => (fwdHit f y : ℝ)) :=
    continuous_subtypeVal.measurable.comp (measurable_fwdHit y)
  have hτ : Measurable τ :=
    continuous_projIcc.measurable.comp (measurable_const.min hhitReal)
  change Measurable (fun f : C(I, ℝ) => f (τ f))
  exact continuous_eval.measurable.comp (measurable_id.prodMk hτ)

/-- Each stopped backward-path coordinate is measurable in the underlying path. -/
theorem measurable_bwdPiece (y : ℝ) :
    Measurable (fun f : C(I, ℝ) => bwdPiece f y) := by
  apply measurable_pi_iff.mpr
  intro s
  let τ : C(I, ℝ) → I := fun f =>
    Set.projIcc 0 1 zero_le_one (max (1 - (s : ℝ)) (bwdHit f y))
  have hhitReal : Measurable (fun f : C(I, ℝ) => (bwdHit f y : ℝ)) :=
    continuous_subtypeVal.measurable.comp (measurable_bwdHit y)
  have hτ : Measurable τ :=
    continuous_projIcc.measurable.comp (measurable_const.max hhitReal)
  change Measurable (fun f : C(I, ℝ) => f (τ f))
  exact continuous_eval.measurable.comp (measurable_id.prodMk hτ)

/-- Each normalized middle-path coordinate is measurable in the underlying path. -/
theorem measurable_midPiece (y : ℝ) :
    Measurable (fun f : C(I, ℝ) => midPiece f y) := by
  apply measurable_pi_iff.mpr
  intro u
  have hF : Measurable (fun f : C(I, ℝ) => (fwdHit f y : ℝ)) :=
    continuous_subtypeVal.measurable.comp (measurable_fwdHit y)
  have hB : Measurable (fun f : C(I, ℝ) => (bwdHit f y : ℝ)) :=
    continuous_subtypeVal.measurable.comp (measurable_bwdHit y)
  let τ : C(I, ℝ) → I := fun f => Set.projIcc 0 1 zero_le_one
    ((1 - (u : ℝ)) * (fwdHit f y : ℝ) + (u : ℝ) * (bwdHit f y : ℝ))
  have hτ : Measurable τ := by
    apply continuous_projIcc.measurable.comp
    exact (measurable_const.mul hF).add (measurable_const.mul hB)
  have hnum : Measurable (fun f : C(I, ℝ) => f (τ f) + y) := by
    exact (continuous_eval.measurable.comp (measurable_id.prodMk hτ)).add measurable_const
  have hden : Measurable (fun f : C(I, ℝ) =>
      Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) :=
    Real.continuous_sqrt.measurable.comp (hB.sub hF)
  change Measurable (fun f : C(I, ℝ) =>
    (f (τ f) + y) / Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)))
  exact hnum.div hden

/-- Measurable tests of the three bridge pieces, restricted to paths with a nonempty middle. -/
theorem measurable_twoSided_test (y : ℝ)
    (G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun f : C(I, ℝ) =>
      if fwdHit f y < bwdHit f y then
        G (fwdPiece f y, bwdPiece f y, midPiece f y) else 0) := by
  have hpieces : Measurable (fun f : C(I, ℝ) =>
      (fwdPiece f y, bwdPiece f y, midPiece f y)) :=
    (measurable_fwdPiece y).prodMk
      ((measurable_bwdPiece y).prodMk (measurable_midPiece y))
  have htest : Measurable (fun f : C(I, ℝ) =>
      G (fwdPiece f y, bwdPiece f y, midPiece f y)) := hG.comp hpieces
  have hcond : MeasurableSet {f : C(I, ℝ) | fwdHit f y < bwdHit f y} :=
    measurableSet_lt (measurable_fwdHit y) (measurable_bwdHit y)
  exact Measurable.ite hcond htest measurable_const

/-- A nonempty closed sublevel set on the half-line attains its first-hit time. -/
theorem hitBelow_spec {w : ℝ≥0 → ℝ} {y : ℝ} (hw : Continuous w)
    (hHit : {s : ℝ≥0 | w s ≤ -y}.Nonempty) : w (hitBelow w y) ≤ -y := by
  exact IsClosed.csInf_mem (isClosed_le hw continuous_const) hHit
    ⟨0, fun s _ => s.2⟩
/-- Every time below the level is at or after the half-line first hit. -/
theorem hitBelow_le_of_mem {w : ℝ≥0 → ℝ} {y : ℝ} {s : ℝ≥0}
    (hs : w s ≤ -y) : hitBelow w y ≤ s :=
  csInf_le ⟨0, fun t _ => t.2⟩ (show s ∈ {t : ℝ≥0 | w t ≤ -y} from hs)
/-- The junk-zero convention makes a sublevel set with no hit part of every lower sublevel of
`hitBelow`. -/
theorem hitBelow_le_iff {w : ℝ≥0 → ℝ} {y : ℝ} {a : ℝ≥0} :
    (hw : Continuous w) →
    hitBelow w y ≤ a ↔
      ¬ {t : ℝ≥0 | w t ≤ -y}.Nonempty ∨ ∃ t ≤ a, w t ≤ -y := by
  intro hw
  by_cases hHit : {t : ℝ≥0 | w t ≤ -y}.Nonempty
  · constructor
    · intro hle
      exact Or.inr ⟨hitBelow w y, hle, hitBelow_spec hw hHit⟩
    · rintro (hEmpty | ⟨t, hta, ht⟩)
      · exact False.elim (hEmpty hHit)
      · exact (hitBelow_le_of_mem ht).trans hta
  · have hempty : {t : ℝ≥0 | w t ≤ -y} = ∅ := Set.not_nonempty_iff_eq_empty.mp hHit
    have hzero : hitBelow w y = 0 := by
      change sInf {t : ℝ≥0 | w t ≤ -y} = 0
      rw [hempty]
      exact NNReal.sInf_empty
    rw [hzero]
    simp [hHit]

/-- A compact time window has a measurable event of containing a level hit. -/
private theorem measurable_hitOnIic (a : ℝ≥0) (y : ℝ) :
    MeasurableSet {w : C(ℝ≥0, ℝ) | ∃ t : Set.Iic a, w t ≤ -y} := by
  have hcompactIic : IsCompact (Set.Iic a : Set ℝ≥0) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have hcompact : CompactSpace (Set.Iic a) := isCompact_iff_compactSpace.mp hcompactIic
  have hclosed : IsClosed {q : C(ℝ≥0, ℝ) × Set.Iic a | q.1 q.2 ≤ -y} := by
    refine isClosed_le ?_ continuous_const
    exact continuous_eval.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hproj := isClosedMap_fst_of_compactSpace
    (X := C(ℝ≥0, ℝ)) (Y := Set.Iic a) _ hclosed
  have hset : {w : C(ℝ≥0, ℝ) | ∃ t : Set.Iic a, w t ≤ -y} =
      Prod.fst '' {q : C(ℝ≥0, ℝ) × Set.Iic a | q.1 q.2 ≤ -y} := by
    ext w
    simp
  rw [hset]
  exact hproj.measurableSet

/-- The first half-line sublevel time is measurable on the continuous-path space. -/
theorem measurable_hitBelow (y : ℝ) :
    Measurable (fun w : C(ℝ≥0, ℝ) => hitBelow (fun t => w t) y) := by
  refine measurable_of_Iic fun a => ?_
  have hnonempty : MeasurableSet
      {w : C(ℝ≥0, ℝ) | {t : ℝ≥0 | w t ≤ -y}.Nonempty} := by
    have hcover : {w : C(ℝ≥0, ℝ) | {t : ℝ≥0 | w t ≤ -y}.Nonempty} =
        ⋃ n : ℕ, {w : C(ℝ≥0, ℝ) | ∃ t : Set.Iic (n : ℝ≥0), w t ≤ -y} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.nonempty_def]
      constructor
      · rintro ⟨t, ht⟩
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact ⟨n, ⟨⟨t, le_of_lt hn⟩, ht⟩⟩
      · rintro ⟨n, ⟨t, ht⟩⟩
        exact ⟨t, ht⟩
    rw [hcover]
    exact MeasurableSet.iUnion fun n => measurable_hitOnIic n y
  have hbyA : MeasurableSet
      {w : C(ℝ≥0, ℝ) | ∃ t : ℝ≥0, t ≤ a ∧ w t ≤ -y} := by
    have hset : {w : C(ℝ≥0, ℝ) | ∃ t : ℝ≥0, t ≤ a ∧ w t ≤ -y} =
        {w : C(ℝ≥0, ℝ) | ∃ t : Set.Iic a, w t ≤ -y} := by
      ext w
      simp
    rw [hset]
    exact measurable_hitOnIic a y
  have hpre : (fun w : C(ℝ≥0, ℝ) => hitBelow (fun t => w t) y) ⁻¹' Set.Iic a =
      {w | ¬ {t : ℝ≥0 | w t ≤ -y}.Nonempty} ∪
        {w : C(ℝ≥0, ℝ) | ∃ t : ℝ≥0, t ≤ a ∧ w t ≤ -y} := by
    ext w
    exact hitBelow_le_iff w.continuous
  rw [hpre]
  exact hnonempty.compl.union hbyA

/-- The stopped half-line path is measurable as a raw function-valued map. -/
theorem measurable_stopBelow (y : ℝ) :
    Measurable (fun w : C(ℝ≥0, ℝ) => stopBelow (fun t => w t) y) := by
  apply measurable_pi_iff.mpr
  intro s
  let τ : C(ℝ≥0, ℝ) → ℝ≥0 := fun w => min s (hitBelow (fun t => w t) y)
  have hτ : Measurable τ := measurable_const.min (measurable_hitBelow y)
  change Measurable (fun w : C(ℝ≥0, ℝ) => w (τ w))
  exact continuous_eval.measurable.comp (measurable_id.prodMk hτ)

/-- Before the first hit, stopping does not change the path. -/
theorem stopBelow_eq_of_le_hit {w : ℝ≥0 → ℝ} {y : ℝ} {s : ℝ≥0}
    (hs : s ≤ hitBelow w y) : stopBelow w y s = w s := by
  simp [stopBelow, min_eq_left hs]
/-- Stopping a continuous path at its first-hit time preserves continuity. -/
theorem continuous_stopBelow {w : ℝ≥0 → ℝ} {y : ℝ} (hw : Continuous w) :
    Continuous (stopBelow w y) := by
  exact hw.comp (continuous_id.min continuous_const)
/-- A Brownian increment over any deterministic interval is independent of the whole past. -/
theorem indepFun_brownian_increment_past_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (s u : ℝ≥0) :
    IndepFun (fun ω => W (s + u) ω - W s ω)
      (fun ω (t : Set.Iic s) => W t ω) P := by
  have hind := hW.toIsPreBrownianReal.indepFun_shift s
  have hcomp := hind.comp (measurable_pi_apply u) measurable_id
  simpa [Function.comp_def] using hcomp

/-- A Brownian increment over a deterministic interval has the centered Gaussian law with
variance equal to the interval length. -/
theorem hasLaw_brownian_increment_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (s u : ℝ≥0) :
    HasLaw (fun ω => W (s + u) ω - W s ω) (ProbabilityTheory.gaussianReal 0 u) P := by
  simpa [Function.comp_def] using
    (hW.toIsPreBrownianReal.shift s).hasLaw_eval u
end LISPowerLaw.Proofs.BridgeDecomp

end
