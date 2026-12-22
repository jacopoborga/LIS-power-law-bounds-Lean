module

public import Mathlib
public import LISPowerLaw.Frozen.D101_branchingPast
public import LISPowerLaw.Proofs.CellMeasurability.Minima

/-! Monotonicity of the raw branching past at rational deterministic heights. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
set_option linter.style.haveILetI false

private abbrev PastObservation (k : ℕ) :=
  (I → ℝ) × (ℕ → Sign → Prop) ×
    (Fin k → Set.Ici (0 : ℚ) → I × I)

private noncomputable def pastObservation {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (h : Set.Ici (0 : ℝ)) : Ω → PastObservation k := fun ω =>
  ((fun t : I => min (e ω t) (h : ℝ)),
    (fun j sg => ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m ∧
      e ω m ≤ (h : ℝ) ∧ MinSign (e ω) (s ω) m sg),
    (fun i q =>
      (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))),
        sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))))))

private theorem branchingPast_eq_comap_pastObservation
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (h : Set.Ici (0 : ℝ)) :
    branchingPast e s U h =
      MeasurableSpace.comap (pastObservation e s U h) inferInstance := by
  unfold branchingPast pastObservation
  rfl

private noncomputable def intervalMinimumSelector (j : ℕ) : C(I, ℝ) → I :=
  Classical.choose
    (LISPowerLaw.Proofs.CellMeasurability.exists_measurable_ratIntervalMin j)

private def rationalIntervalClosed (j : ℕ) : Set I :=
  {x | (ratInterval j).1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (ratInterval j).2}

/-- The minimum of a path on a rational interval, with a measurable default when that interval
does not meet the unit interval. -/
private noncomputable def intervalCutoffMinimum (j : ℕ) (b : ℝ) (f : C(I, ℝ)) : ℝ :=
  by
    classical
    exact if intervalMinimumSelector j f ∈ rationalIntervalClosed j then
      f (intervalMinimumSelector j f) else b

private theorem measurable_intervalCutoffMinimum (j : ℕ) (b : ℝ) :
    Measurable (intervalCutoffMinimum j b) := by
  classical
  let M := intervalMinimumSelector j
  let K := rationalIntervalClosed j
  have hM : Measurable M :=
    (Classical.choose_spec
      (LISPowerLaw.Proofs.CellMeasurability.exists_measurable_ratIntervalMin j)).1
  have hK : IsClosed K := by
    change IsClosed {x : I | (ratInterval j).1 ≤ (x : ℝ) ∧
      (x : ℝ) ≤ (ratInterval j).2}
    exact (isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const)
  have hpair : Measurable (fun f : C(I, ℝ) => (f, M f)) :=
    measurable_id.prodMk hM
  have hEval : Measurable fun z : C(I, ℝ) × I => z.1 z.2 :=
    continuous_eval.measurable
  have hvalue : Measurable fun f : C(I, ℝ) => f (M f) := hEval.comp hpair
  have hmem : MeasurableSet {f : C(I, ℝ) | M f ∈ K} :=
    hK.measurableSet.preimage hM
  unfold intervalCutoffMinimum
  change Measurable fun f => if M f ∈ K then f (M f) else b
  exact hvalue.piecewise hmem measurable_const

private theorem intervalCutoffMinimum_eq_of_uniqueMinimum
    {j : ℕ} {b : ℝ} {f : C(I, ℝ)} {m : I}
    (hm : IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m)
    (hmb : f m ≤ b) :
    intervalCutoffMinimum j b
      ⟨fun x => min (f x) b, by fun_prop⟩ = f m := by
  classical
  let g : C(I, ℝ) := ⟨fun x => min (f x) b, by fun_prop⟩
  let M := intervalMinimumSelector j
  let K := rationalIntervalClosed j
  have hmin : intervalCutoffMinimum j b g =
      (if M g ∈ K then g (M g) else b) := by
    unfold intervalCutoffMinimum
    rfl
  by_cases hmb' : f m < b
  · have hgmin : IsUniqueMinOn g (ratInterval j).1 (ratInterval j).2 m := by
      refine ⟨hm.1, hm.2.1, ?_⟩
      intro u hua hub hne
      have hfu : f m < f u := hm.2.2 u hua hub hne
      change min (f m) b < min (f u) b
      simpa only [min_eq_left hmb'.le] using (lt_min hfu hmb')
    have hMg : M g = m :=
      (Classical.choose_spec
        (LISPowerLaw.Proofs.CellMeasurability.exists_measurable_ratIntervalMin j)).2.2
        g m hgmin
    have hmK : m ∈ K := ⟨hm.1.le, hm.2.1.le⟩
    rw [hmin, hMg]
    split_ifs
    · exact min_eq_left hmb'.le
  · have hEq : f m = b := le_antisymm hmb (not_lt.mp hmb')
    rw [hmin]
    split_ifs with hMK
    ·
      have hge : b ≤ f (M g) := by
        by_cases heq : M g = m
        · rw [heq, hEq]
        · have hs := (hm.2.2 (M g) hMK.1 hMK.2 heq).le
          rw [hEq] at hs
          exact hs
      simp [g, min_eq_right hge, hEq]
    · exact hEq.symm

private theorem pastSignObservation_eq_of_le
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (a b : Set.Ici (0 : ℝ)) (hab : (a : ℝ) ≤ (b : ℝ))
    (ω : Ω) (j : ℕ) (sg : Sign) :
    (pastObservation e s U a ω).2.1 j sg ↔
      (pastObservation e s U b ω).2.1 j sg ∧
        intervalCutoffMinimum j (b : ℝ)
          ⟨fun x => min (e ω x) (b : ℝ), by fun_prop⟩ ≤ (a : ℝ) := by
  constructor
  · rintro ⟨m, hm01, hmin, hma, hsign⟩
    have hmb : e ω m ≤ (b : ℝ) := hma.trans hab
    refine ⟨⟨m, hm01, hmin, hmb, hsign⟩, ?_⟩
    rw [intervalCutoffMinimum_eq_of_uniqueMinimum hmin hmb]
    exact hma
  · rintro ⟨⟨m, hm01, hmin, hmb, hsign⟩, hcut⟩
    have hval := intervalCutoffMinimum_eq_of_uniqueMinimum hmin hmb
    rw [hval] at hcut
    exact ⟨m, hm01, hmin, hcut, hsign⟩

/-- The raw branching pasts are nested at rational heights. Path truncations compose, cell probes
at a lower rational level are present among the higher-level probes, and minimum-sign cuts are
recovered from the measurable interval minimum of the higher truncated path. -/
theorem branchingPast_mono_rational
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    branchingPast e s U ⟨(a : ℝ), by
      change (0 : ℝ) ≤ (a : ℝ)
      exact_mod_cast ha⟩ ≤
      branchingPast e s U ⟨(b : ℝ), by
      change (0 : ℝ) ≤ (b : ℝ)
      exact_mod_cast hb⟩ := by
  let ar : Set.Ici (0 : ℝ) := ⟨(a : ℝ), by
    change (0 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha⟩
  let br : Set.Ici (0 : ℝ) := ⟨(b : ℝ), by
    change (0 : ℝ) ≤ (b : ℝ)
    exact_mod_cast hb⟩
  have habR : (ar : ℝ) ≤ (br : ℝ) := by
    change (a : ℝ) ≤ (b : ℝ)
    exact_mod_cast hab
  let obsA := pastObservation e s U ar
  let obsB := pastObservation e s U br
  have hstate : Measurable[branchingPast e s U br] obsB := by
    rw [branchingPast_eq_comap_pastObservation]
    exact comap_measurable obsB
  letI : MeasurableSpace Ω := branchingPast e s U br
  have hpathFun : Measurable[branchingPast e s U br] (fun ω => (obsB ω).1) :=
    measurable_fst.comp hstate
  let trunc : Ω → C(I, ℝ) := fun ω =>
    ⟨fun t : I => min (e ω t) (br : ℝ), by fun_prop⟩
  have hpath : Measurable[branchingPast e s U br] trunc := by
    have hEval :
        (Measurable[branchingPast e s U br] trunc ↔
          ∀ t, Measurable[branchingPast e s U br] (fun ω => trunc ω t)) :=
      @ContinuousMap.measurable_iff_eval I ℝ _ _ _ _ _ _ _ _ Ω
        (branchingPast e s U br) trunc
    apply hEval.2
    intro t
    have heval : Measurable[branchingPast e s U br] (fun ω => (obsB ω).1 t) :=
      (measurable_pi_apply t).comp hpathFun
    have heq : (fun ω => trunc ω t) = (fun ω => (obsB ω).1 t) := by
      funext ω
      rfl
    rw [heq]
    exact heval
  have hsign (j : ℕ) (sg : Sign) :
      Measurable[branchingPast e s U br]
        (fun ω => (obsA ω).2.1 j sg) := by
    apply (@measurableSet_setOfPred Ω (branchingPast e s U br)).1
    have hup : Measurable[branchingPast e s U br]
        (fun ω => (obsB ω).2.1 j sg) :=
      (measurable_pi_apply sg).comp
        ((measurable_pi_apply j).comp
          (measurable_fst.comp (measurable_snd.comp hstate)))
    let val : Ω → ℝ := fun ω => intervalCutoffMinimum j (br : ℝ) (trunc ω)
    have hval : Measurable[branchingPast e s U br] val :=
      (measurable_intervalCutoffMinimum j (br : ℝ)).comp hpath
    have hcut : MeasurableSet[branchingPast e s U br] {ω | val ω ≤ (ar : ℝ)} :=
      measurableSet_Iic.preimage hval
    have hevent : MeasurableSet[branchingPast e s U br]
        {ω | (obsB ω).2.1 j sg ∧ val ω ≤ (ar : ℝ)} := by
      have hsignSet : MeasurableSet[branchingPast e s U br]
          {ω | (obsB ω).2.1 j sg} :=
        (@measurableSet_setOfPred Ω (branchingPast e s U br)).2 hup
      exact hsignSet.inter hcut
    have hEq : {ω | (obsA ω).2.1 j sg} =
        {ω | (obsB ω).2.1 j sg ∧ val ω ≤ (ar : ℝ)} := by
      ext ω
      exact pastSignObservation_eq_of_le e s U ar br habR ω j sg
    rw [hEq]
    exact hevent
  have hcell (i : Fin k) (q : Set.Ici (0 : ℚ)) :
      Measurable[branchingPast e s U br] (fun ω => (obsA ω).2.2 i q) := by
    let qa : Set.Ici (0 : ℚ) := ⟨min q.val a, by
      show (0 : ℚ) ≤ min q.val a
      exact le_min q.property ha⟩
    have hprobe : Measurable[branchingPast e s U br]
        (fun ω => (obsB ω).2.2 i qa) :=
      (measurable_pi_apply qa).comp
        ((measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_snd.comp hstate)))
    have hEq : (fun ω => (obsA ω).2.2 i q) = (fun ω => (obsB ω).2.2 i qa) := by
      funext ω
      simp only [obsA, obsB, pastObservation]
      have hqa : qa.val ≤ b := le_trans (min_le_right _ _) hab
      have hlevel : min ((qa : ℚ) : ℝ) (br : ℝ) = (qa : ℚ) := by
        apply min_eq_left
        change (qa.val : ℝ) ≤ (b : ℝ)
        exact_mod_cast hqa
      have hlevelA : min ((q : ℚ) : ℝ) (ar : ℝ) =
          min ((qa : ℚ) : ℝ) (br : ℝ) := by
        change min (q.val : ℝ) (a : ℝ) = min ((min q.val a : ℚ) : ℝ) (b : ℝ)
        have hqa_le_b : min q.val a ≤ b := le_trans (min_le_right _ _) hab
        exact_mod_cast (min_eq_left hqa_le_b).symm
      rw [hlevelA, hlevel]
    rw [hEq]
    exact hprobe
  have hpathLow : Measurable[branchingPast e s U br]
      (fun ω => (obsA ω).1) := by
    apply measurable_pi_iff.mpr
    intro t
    have hconst : Measurable[branchingPast e s U br]
        (fun _ : Ω => (ar : ℝ)) := measurable_const
    have hcoord : Measurable[branchingPast e s U br]
        (fun ω => min ((obsB ω).1 t) (ar : ℝ)) :=
      ((measurable_pi_apply t).comp hpathFun).min
        hconst
    have heq : (fun ω => (obsA ω).1 t) =
        (fun ω => min ((obsB ω).1 t) (ar : ℝ)) := by
      funext ω
      simp only [obsA, obsB, pastObservation]
      change min (e ω t) (a : ℝ) =
        min (min (e ω t) (b : ℝ)) (a : ℝ)
      rw [min_assoc, min_eq_right habR]
    rw [heq]
    exact hcoord
  have hsignFun : Measurable[branchingPast e s U br]
      (fun ω => fun j sg => (obsA ω).2.1 j sg) := by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro sg
    exact hsign j sg
  have hcellFun : Measurable[branchingPast e s U br]
      (fun ω => fun i q => (obsA ω).2.2 i q) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro q
    exact hcell i q
  have hobsA : Measurable[branchingPast e s U br] obsA :=
    hpathLow.prodMk (hsignFun.prodMk hcellFun)
  intro S hS
  rcases (MeasurableSpace.measurableSet_comap).1 hS with ⟨T, hT, hpre⟩
  have hTpre : MeasurableSet[branchingPast e s U br] (obsA ⁻¹' T) :=
    hT.preimage hobsA
  rw [← hpre]
  exact hTpre

end LISPowerLaw.Proofs.StrongBranching

end
