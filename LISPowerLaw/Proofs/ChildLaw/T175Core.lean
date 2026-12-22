module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.LowerBoundCells.T172
public import LISPowerLaw.Proofs.CellMeasurability.Minima
public import LISPowerLaw.Proofs.ChildLaw.CountEvent
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity

@[expose] public section

universe u

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

noncomputable def branchingPastState {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) := fun (ω : Ω) =>
  ((fun t : I => min (e ω t) (h : ℝ)),
    (fun (j : ℕ) (sg : Sign) => ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m ∧
      e ω m ≤ (h : ℝ) ∧ MinSign (e ω) (s ω) m sg),
    (fun (i : Fin k) (q : Set.Ici (0 : ℚ)) =>
      (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))),
        sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))))))

theorem measurable_branchingPastState {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) :
    Measurable[branchingPast e s U h] (branchingPastState e s U h) :=
  comap_measurable (branchingPastState e s U h)

/-- The truncated path is observable in the σ-algebra `branchingPast`; it is its first
coordinate. -/
theorem branchingPast_truncatedPath_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) :
    Measurable[branchingPast e s U h] (fun (ω : Ω) => fun (t : I) => min (e ω t) (h : ℝ)) := by
  have hstate := measurable_branchingPastState e s U h
  have hfst := measurable_fst.comp hstate
  change Measurable[branchingPast e s U h]
    (fun ω => (fun t : I => min (e ω t) (h : ℝ)))
  exact hfst

/-- Since the original sample paths are continuous, the truncated path is measurable as a
continuous-map-valued random variable in the `branchingPast` σ-algebra. -/
theorem branchingPast_truncatedContinuousPath_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) :
    Measurable[branchingPast e s U h]
      (fun ω => (⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ : C(I, ℝ))) := by
  have hEval :
      (Measurable[branchingPast e s U h]
        (fun ω => (⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ : C(I, ℝ))) ↔
       ∀ t, Measurable[branchingPast e s U h]
        (fun ω => (⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ : C(I, ℝ)) t)) :=
    @ContinuousMap.measurable_iff_eval I ℝ _ _ _ _ _ _ _ _ Ω
      (branchingPast e s U h)
      (fun ω => (⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ : C(I, ℝ)))
  exact hEval.2 fun t => (measurable_pi_apply t).comp
    (branchingPast_truncatedPath_measurable e s U h)
/-- Each encoded rational-interval minimum-sign observation is measurable in `branchingPast`. -/
theorem branchingPast_minSignObservation_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (j : ℕ) (sg : Sign) :
    Measurable[branchingPast e s U h]
      (fun ω => (branchingPastState e s U h ω).2.1 j sg) := by
  have hstate := measurable_branchingPastState e s U h
  exact (measurable_pi_apply sg).comp
    ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp hstate)))

/-- The rational-interval local-minimum sign event is measurable in `branchingPast`. -/
theorem branchingPast_minSignObservation_event_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (j : ℕ) (sg : Sign) :
    MeasurableSet[branchingPast e s U h]
      {ω | ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
        IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m ∧
        e ω m ≤ (h : ℝ) ∧ MinSign (e ω) (s ω) m sg} := by
  have hm := branchingPast_minSignObservation_measurable e s U h j sg
  exact (@measurableSet_setOfPred Ω (branchingPast e s U h) _).2 hm

/-- Each tagged-cell endpoint probe encoded by `branchingPast` is measurable in its σ-algebra. -/
theorem branchingPast_cellEndpointObservation_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    Measurable[branchingPast e s U h]
      (fun ω => (branchingPastState e s U h ω).2.2 i q) := by
  have hstate := measurable_branchingPastState e s U h
  exact (measurable_pi_apply q).comp
    ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp hstate)))

/-- A finite positive-split height lies below a cutoff exactly when one of its defining
qualifying heights lies below that cutoff. Finiteness follows from the fixed positive jump size. -/
theorem positiveSplitHeight_le_iff_exists_candidate (f : C(I, ℝ)) (s : ℕ → Sign)
    (t : I) (δ : Set.Ioi (0 : ℝ)) (b : ℝ) :
    positiveSplitHeight f s t δ ≤ (b : EReal) ↔
      ∃ h : ℝ, 0 < h ∧ h ∈ branchingHeights f s Sign.plus ∧
        (δ : ℝ) ≤ taggedFragmentLengthLeft f t h - taggedFragmentLength f t h ∧
        (δ : ℝ) ≤ taggedFragmentLength f t h ∧
        1 / 2 < taggedFragmentLength f t h ∧ (h : EReal) ≤ (b : EReal) := by
  constructor
  · intro hHb
    have hHne : positiveSplitHeight f s t δ ≠ ⊤ := by
      intro htop
      simp [htop] at hHb
    have hHtop : positiveSplitHeight f s t δ < ⊤ := lt_top_iff_ne_top.mpr hHne
    obtain ⟨h, hpos, hbranch, hgap, hlength, hhalf, hrepr⟩ :=
      LISPowerLaw.Proofs.LowerBoundCells.exists_attained_positiveSplitHeight hHtop
    refine ⟨h, hpos, hbranch, hgap, hlength, hhalf, ?_⟩
    rw [hrepr]
    exact hHb
  · rintro ⟨h, hpos, hbranch, hgap, hlength, hhalf, hhb⟩
    calc
      positiveSplitHeight f s t δ ≤ (h : EReal) := by
        unfold positiveSplitHeight
        exact iInf₂_le (α := EReal) h ⟨hpos, hbranch, hgap, hlength, hhalf⟩
      _ ≤ (b : EReal) := hhb

/-- A positive branching height carries the rational-interval minimum and sign witness recorded
by `branchingPast`. This is the pointwise sign reconstruction needed at the split height. -/
theorem branchingHeight_has_minSignObservation (f : C(I, ℝ)) (s : ℕ → Sign)
    {h : ℝ} (hh : h ∈ branchingHeights f s Sign.plus) :
    ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧ f m = h ∧
      ∃ j : ℕ, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧
        (∀ i < j, ¬ IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2 m) ∧
        s j = Sign.plus := by
  rcases hh with ⟨m, hm, hsign, rfl⟩
  rcases hsign with ⟨j, hj, hleast, hsg⟩
  exact ⟨m, hm, rfl, j, hj, hleast, hsg⟩
/-- The infimum of a continuous path on a fixed rational interval is a measurable function of
the path. The empty-interval value is defined as zero and is irrelevant when a minimum witness
exists. -/
noncomputable def ratIntervalMinimumValue (j : ℕ) (f : C(I, ℝ)) : EReal := by
  classical
  let K : Set I := {x | (ratInterval j).1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (ratInterval j).2}
  exact if K.Nonempty then ⨅ x : K, (f x : EReal) else 0

theorem measurable_ratIntervalMinimumValue (j : ℕ) :
    Measurable (ratIntervalMinimumValue j : C(I, ℝ) → EReal) := by
  classical
  let K : Set I := {x | (ratInterval j).1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (ratInterval j).2}
  have hEvalx (x : K) : Continuous (fun f : C(I, ℝ) => (f x : EReal)) :=
    continuous_coe_real_ereal.comp
      (continuous_eval.comp (continuous_id.prodMk continuous_const))
  have hEvalf (f : C(I, ℝ)) : Continuous (fun x : K => (f x : EReal)) :=
    continuous_coe_real_ereal.comp
      ((continuous_eval.comp (continuous_const.prodMk continuous_id)).comp continuous_subtypeVal)
  have hInf' : Measurable (⨅ x : K, fun f : C(I, ℝ) => (f x : EReal)) :=
    measurable_iInf_of_upperSemicontinuous
      (fun x => (hEvalx x).measurable)
      (fun f => (hEvalf f).upperSemicontinuous)
  have hInf : Measurable (fun f : C(I, ℝ) => ⨅ x : K, (f x : EReal)) := by
    have hfun : (⨅ x : K, fun f : C(I, ℝ) => (f x : EReal)) =
        fun f : C(I, ℝ) => ⨅ x : K, (f x : EReal) := by
      funext f
      exact iInf_apply
    rw [hfun] at hInf'
    exact hInf'
  change Measurable (fun f : C(I, ℝ) =>
    if K.Nonempty then ⨅ x : K, (f x : EReal) else 0)
  by_cases hK : K.Nonempty
  · simpa only [ite_eq_left hK] using hInf
  · simpa only [ite_eq_right hK] using measurable_const

/-- If an interval records a unique minimum no higher than the cutoff, truncation preserves its
minimum value, including the boundary case where the cutoff equals the minimum. -/
theorem ratIntervalMinimumValue_truncation_eq {j : ℕ} {f : C(I, ℝ)} {cutoff : ℝ} {m : I}
    (hmin : IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m)
    (hbelow : f m ≤ cutoff) :
    ratIntervalMinimumValue j ⟨fun x : I => min (f x) cutoff, by fun_prop⟩ = (f m : EReal) := by
  classical
  let K : Set I := {x | (ratInterval j).1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (ratInterval j).2}
  have hK : K.Nonempty := ⟨m, hmin.1.le, hmin.2.1.le⟩
  let hmK : K := ⟨m, hmin.1.le, hmin.2.1.le⟩
  have hleast : ∀ x : K, f m ≤ f x := by
    intro x
    by_cases hxm : x.1 = m
    · rw [hxm]
    · exact (hmin.2.2 x.1 x.2.1 x.2.2 hxm).le
  have htrunc : ∀ x : K, (f m : EReal) ≤ ((min (f x) cutoff : ℝ) : EReal) := by
    intro x
    exact EReal.coe_le_coe_iff.mpr (le_min (hleast x) hbelow)
  simp only [ratIntervalMinimumValue, K, ite_eq_left hK]
  apply le_antisymm
  · have hle := iInf_le (fun x : K => ((min (f x) cutoff : ℝ) : EReal)) hmK
    have hpoint : (hmK : I) = m := rfl
    rw [hpoint] at hle
    have hmincoe : ((min (f m) cutoff : ℝ) : EReal) = (f m : EReal) :=
      congrArg (fun y : ℝ => (y : EReal)) (min_eq_left hbelow)
    rw [hmincoe] at hle
    exact hle
  · exact le_iInf htrunc

/-- The interval minimum of the truncated continuous path is observable in `branchingPast`. -/
theorem branchingPast_ratIntervalInfimum_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (j : ℕ) :
    Measurable[branchingPast e s U h] (fun ω =>
      ratIntervalMinimumValue j
        ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩) := by
  exact (measurable_ratIntervalMinimumValue j).comp
    (branchingPast_truncatedContinuousPath_measurable e s U h)

/-- When a rational interval has the encoded unique minimum below the cutoff, its observable
truncated minimum value is exactly the original branch height. -/
theorem branchingPast_minSignObservation_value {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (j : ℕ) (ω : Ω)
    (hobs : (branchingPastState e s U h ω).2.1 j Sign.plus) :
    ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧ e ω m ≤ (h : ℝ) ∧
      MinSign (e ω) (s ω) m Sign.plus ∧
      ratIntervalMinimumValue j
        ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ = (e ω m : EReal) := by
  rcases hobs with ⟨m, hm, hmin, hbelow, hsign⟩
  refine ⟨m, hm, hbelow, hsign, ?_⟩
  exact ratIntervalMinimumValue_truncation_eq hmin hbelow

/-- A nonempty tagged cell is the open interval between its infimum and supremum. -/
theorem childLaw_taggedCell_eq_Ioo_endpoints (f : C(I, ℝ)) (t : I) (r : ℝ)
    (hne : (taggedCell f t r).Nonempty) :
    taggedCell f t r = Set.Ioo (sInf (taggedCell f t r)) (sSup (taggedCell f t r)) := by
  let A := taggedCell f t r
  have hAopen : IsOpen A := by simpa [A] using FragmentCells.isOpen_taggedCell f t r
  have hAord : A.OrdConnected := by simpa [A] using FragmentCells.ordConnected_taggedCell f t r
  have hsubset : A ⊆ excursionFragment f r := connectedComponentIn_subset _ _
  ext x
  constructor
  · intro hx
    have hxF : x ∈ excursionFragment f r := hsubset hx
    obtain ⟨a, b, hxI, hI⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, hxF.1.1⟩ ⟨1, hxF.1.2⟩).mp (hAopen.mem_nhds hx)
    obtain ⟨y, hay, hyx⟩ := exists_between hxI.1
    obtain ⟨z, hxz, hzb⟩ := exists_between hxI.2
    have hyA : y ∈ A := hI ⟨hay, hyx.trans hxI.2⟩
    have hzA : z ∈ A := hI ⟨hxI.1.trans hxz, hzb⟩
    constructor
    · exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow A) hyA) hyx
    · exact lt_of_lt_of_le hxz (le_csSup (OrderTop.bddAbove A) hzA)
  · intro hx
    obtain ⟨y, hyA, hyx⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨z, hzA, hxz⟩ := exists_lt_of_lt_csSup hne hx.2
    have hyz : y < z := hyx.trans hxz
    have hxIcc : x ∈ Set.Icc y z := ⟨hyx.le, hxz.le⟩
    have hxU : x ∈ Set.uIcc y z := by
      simpa only [Set.uIcc_of_le hyz.le] using hxIcc
    exact hAord.uIcc_subset hyA hzA hxU

/-- The volume of a nonempty tagged cell is its endpoint difference. -/
theorem taggedFragmentLength_eq_endpointDifference (f : C(I, ℝ)) (t : I) (r : ℝ)
    (hne : (taggedCell f t r).Nonempty) :
    taggedFragmentLength f t r =
      ((sSup (taggedCell f t r) : I) : ℝ) - ((sInf (taggedCell f t r) : I) : ℝ) := by
  let A := taggedCell f t r
  have hcell := childLaw_taggedCell_eq_Ioo_endpoints f t r hne
  obtain ⟨x, hx⟩ := hne
  have hlow : sInf A ≤ x := csInf_le (OrderBot.bddBelow A) hx
  have hhigh : x ≤ sSup A := le_csSup (OrderTop.bddAbove A) hx
  have hInfSup : sInf A < sSup A := by
    have hx' : x ∈ Set.Ioo (sInf A) (sSup A) := by
      rw [← hcell]
      exact hx
    exact hx'.1.trans hx'.2
  have hdiff : 0 ≤ ((sSup A : I) : ℝ) - ((sInf A : I) : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hlow.trans hhigh)
  unfold taggedFragmentLength
  rw [hcell, unitInterval.volume_Ioo]
  rw [csSup_Ioo hInfSup, csInf_Ioo hInfSup]
  simp [ENNReal.toReal_ofReal, hdiff, A]

/-- The length at a rational probe is measurable from the cell endpoint pair recorded by
`branchingPast`; empty cells are assigned the endpoint formula's zero value. -/
theorem branchingPast_rationalProbeLength_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    Measurable[branchingPast e s U h] (fun ω =>
      taggedFragmentLength (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))) := by
  let endpoints : Ω → I × I := fun ω =>
    (branchingPastState e s U h ω).2.2 i q
  have hendpoints : Measurable[branchingPast e s U h] endpoints :=
    branchingPast_cellEndpointObservation_measurable e s U h i q
  have hformula : Measurable fun x : I × I => max (0 : ℝ) ((x.2 : ℝ) - (x.1 : ℝ)) := by
    fun_prop
  have hmeas : Measurable[branchingPast e s U h]
      (fun ω => max (0 : ℝ) ((endpoints ω).2 - (endpoints ω).1)) :=
    hformula.comp hendpoints
  have heq : (fun ω => taggedFragmentLength (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))) =
      fun ω => max (0 : ℝ) ((endpoints ω).2 - (endpoints ω).1) := by
    funext ω
    dsimp [endpoints, branchingPastState]
    let C := taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))
    by_cases hne : C.Nonempty
    · have hlen := taggedFragmentLength_eq_endpointDifference (e ω) (U i ω)
        (min ((q : ℚ) : ℝ) (h : ℝ)) hne
      have hdiff : 0 ≤ ((sSup C : I) : ℝ) - ((sInf C : I) : ℝ) := by
        obtain ⟨x, hx⟩ := hne
        exact sub_nonneg.mpr (by
          exact_mod_cast (csInf_le (OrderBot.bddBelow C) hx).trans
            (le_csSup (OrderTop.bddAbove C) hx))
      rw [hlen]
      simp [C, max_eq_right hdiff]
    · have hC : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [C, hC, taggedFragmentLength]
      exact (sSup (∅ : Set I)).property.2
  rw [heq]
  exact hmeas

/-- The left-length observable formed from nonnegative rational probes below the encoded
minimum value is measurable in `branchingPast`. -/
theorem branchingPast_leftLengthObservable_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (j : ℕ) (i : Fin k) :
    Measurable[branchingPast e s U h] (fun ω =>
      ⨅ q : Set.Ici (0 : ℚ),
        if (((q : ℚ) : ℝ) : EReal) < ratIntervalMinimumValue j
            ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ then
          (taggedFragmentLength (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (h : ℝ)) : EReal)
        else 1) := by
  classical
  apply Measurable.iInf
  intro q
  have hmin := branchingPast_ratIntervalInfimum_measurable e s U h j
  have hprobe := branchingPast_rationalProbeLength_measurable e s U h i q
  have hcond : MeasurableSet[branchingPast e s U h]
      {ω | (((q : ℚ) : ℝ) : EReal) < ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩} := by
    exact measurableSet_lt measurable_const hmin
  have hprobeE : Measurable[branchingPast e s U h] (fun ω =>
      (taggedFragmentLength (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ)) : EReal)) :=
    continuous_coe_real_ereal.measurable.comp hprobe
  exact Measurable.ite hcond hprobeE measurable_const
/-- The right-side rational supremum, restricted to probes above the encoded minimum and below
the cutoff, is measurable in `branchingPast`. -/
theorem branchingPast_rightLengthObservable_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (j : ℕ) (i : Fin k) :
    Measurable[branchingPast e s U h] (fun ω =>
      ⨆ q : Set.Ici (0 : ℚ),
        if ratIntervalMinimumValue j
            ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ <
              (((q : ℚ) : ℝ) : EReal) then
          (taggedFragmentLength (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (h : ℝ)) : EReal)
        else 0) := by
  classical
  apply Measurable.iSup
  intro q
  have hmin := branchingPast_ratIntervalInfimum_measurable e s U h j
  have hprobe := branchingPast_rationalProbeLength_measurable e s U h i q
  have habove : MeasurableSet[branchingPast e s U h]
      {ω | ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (h : ℝ), by fun_prop⟩ <
            (((q : ℚ) : ℝ) : EReal)} := by
    exact measurableSet_lt hmin measurable_const
  have hprobeE : Measurable[branchingPast e s U h] (fun ω =>
      (taggedFragmentLength (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ)) : EReal)) :=
    continuous_coe_real_ereal.measurable.comp hprobe
  exact Measurable.ite habove hprobeE measurable_const
/-- The left tagged-fragment length is the infimum of its rational probes below the height. -/
theorem taggedFragmentLengthLeft_eq_rationalInf (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLengthLeft f t h =
      ⨅ q : ℚ, if (q : ℝ) < h then taggedFragmentLength f t q else 1 := by
  change (⨅ l : Set.Iio h, taggedFragmentLength f t l) = _
  let L : ℝ := ⨅ l : Set.Iio h, taggedFragmentLength f t l
  let R : ℝ := ⨅ q : ℚ, if (q : ℝ) < h then taggedFragmentLength f t q else 1
  have hLbound : BddBelow (Set.range fun l : Set.Iio h => taggedFragmentLength f t l) := by
    refine ⟨0, ?_⟩
    rintro x ⟨l, rfl⟩
    exact ENNReal.toReal_nonneg
  have hRbound : BddBelow (Set.range fun q : ℚ =>
      if (q : ℝ) < h then taggedFragmentLength f t q else 1) := by
    refine ⟨0, ?_⟩
    rintro x ⟨q, rfl⟩
    by_cases hq : (q : ℝ) < h
    · simp only [ite_eq_left hq]
      unfold taggedFragmentLength
      exact ENNReal.toReal_nonneg
    · simp [hq]
  have hLle_one : L ≤ 1 := by
    let l : Set.Iio h := ⟨h - 1, sub_lt_self h zero_lt_one⟩
    exact (ciInf_le hLbound l).trans <| by
      unfold taggedFragmentLength
      exact ENNReal.toReal_mono ENNReal.one_ne_top <| calc
        volume (taggedCell f t l) ≤ volume Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp
  apply le_antisymm
  · apply le_ciInf
    intro q
    by_cases hq : (q : ℝ) < h
    · simpa [hq] using (ciInf_le hLbound (⟨q, hq⟩ : Set.Iio h))
    · simpa [hq] using hLle_one
  · apply le_ciInf
    intro l
    obtain ⟨q, hlq, hqh⟩ := exists_rat_btwn l.2
    have hqterm : (if (q : ℝ) < h then taggedFragmentLength f t q else 1) =
        taggedFragmentLength f t q := by simp [hqh]
    calc
      R ≤ (if (q : ℝ) < h then taggedFragmentLength f t q else 1) := ciInf_le hRbound q
      _ = taggedFragmentLength f t q := hqterm
      _ ≤ taggedFragmentLength f t l := taggedFragmentLength_antitone f t (le_of_lt hlq)

/-- The tagged-cell length at a level is the supremum of its lengths at strictly higher
levels. This is the right-continuity fact needed to recover the exact split-level length from
past observations. -/
theorem taggedFragmentLength_eq_sSup_strictlyHigher (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLength f t h =
      sSup (taggedFragmentLength f t '' Set.Ioi h) := by
  have hcontIci : ContinuousWithinAt (taggedFragmentLength f t) (Set.Ici h) h :=
    LISPowerLaw.Proofs.FragmentCells.continuousWithinAt_taggedFragmentLength f t h
  have hcont : ContinuousWithinAt (taggedFragmentLength f t) (Set.Ioi h) h := by
    exact continuousWithinAt_Ioi_iff_Ici.mpr hcontIci
  have hmono := taggedFragmentLength_antitone f t
  have hlim := hmono.tendsto_nhdsGT h
  exact tendsto_nhds_unique hcont.tendsto hlim

/-- At a negative level, a nonnegative path has the whole open unit interval as its tagged
cell, so its tagged-fragment length is one. -/
theorem taggedFragmentLength_eq_one_of_nonneg_of_negLevel (f : C(I, ℝ)) (t : I) (q : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hf : ∀ x : I, 0 ≤ f x) (hq : q < 0) :
    taggedFragmentLength f t q = 1 := by
  have hfrag : excursionFragment f q = Set.Ioo (0 : I) 1 := by
    ext x
    simp only [excursionFragment, Set.mem_ofPred_eq]
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, lt_of_lt_of_le hq (hf x)⟩
  have hcell : taggedCell f t q = Set.Ioo (0 : I) 1 := by
    unfold taggedCell
    rw [hfrag]
    exact isPreconnected_Ioo.connectedComponentIn ht
  unfold taggedFragmentLength
  rw [hcell, unitInterval.volume_Ioo]
  simp

private theorem taggedFragmentLength_le_one (f : C(I, ℝ) ) (t : I) (q : ℝ) :
    taggedFragmentLength f t q ≤ 1 := by
  unfold taggedFragmentLength
  have hvol : volume (taggedCell f t q) ≤ (1 : ℝ≥0∞) := calc
    volume (taggedCell f t q) ≤ volume Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := by simp
  exact ENNReal.toReal_mono ENNReal.one_ne_top hvol

private theorem taggedFragmentLength_nonneg (f : C(I, ℝ)) (t : I) (q : ℝ) :
    0 ≤ taggedFragmentLength f t q := by
  unfold taggedFragmentLength
  exact ENNReal.toReal_nonneg

/-- Rational probes strictly above a level are cofinal in the exact tagged-fragment length. -/
theorem taggedFragmentLength_eq_iSup_ratAbove (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLength f t h =
      sSup (Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
        taggedFragmentLength f t (q : ℝ)) := by
  let S : Set ℝ := taggedFragmentLength f t '' Set.Ioi h
  have hSbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro x ⟨r, _hr, hxr⟩
    rw [← hxr]
    exact taggedFragmentLength_le_one f t r
  have hQ : Nonempty {q : ℚ // h < (q : ℝ)} := by
    obtain ⟨q, hq₁, _hq₂⟩ := exists_rat_btwn (show h < h + 1 by linarith)
    exact ⟨⟨q, hq₁⟩⟩
  have hSne : S.Nonempty := by
    rcases hQ with ⟨q⟩
    exact ⟨taggedFragmentLength f t (q : ℝ), ⟨(q : ℝ), q.2, rfl⟩⟩
  have hRbdd : BddAbove (Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
      taggedFragmentLength f t (q : ℝ)) := by
    refine ⟨1, ?_⟩
    rintro x ⟨q, rfl⟩
    exact taggedFragmentLength_le_one f t (q : ℝ)
  have hRne : (Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
      taggedFragmentLength f t (q : ℝ)).Nonempty := by
    rcases hQ with ⟨q⟩
    exact ⟨taggedFragmentLength f t (q : ℝ), ⟨q, rfl⟩⟩
  have hsup : sSup S = sSup (Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
      taggedFragmentLength f t (q : ℝ)) := by
    apply le_antisymm
    · apply csSup_le hSne
      intro x hx
      obtain ⟨r, hr, hxr⟩ := hx
      rw [← hxr]
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hr
      calc
        taggedFragmentLength f t r ≤ taggedFragmentLength f t (q : ℝ) :=
          taggedFragmentLength_antitone f t (by exact_mod_cast hq₂.le)
        _ ≤ sSup (Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
            taggedFragmentLength f t (q : ℝ)) :=
          le_csSup hRbdd ⟨⟨q, hq₁⟩, rfl⟩
    · change sSup (Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
        taggedFragmentLength f t (q : ℝ)) ≤ sSup S
      apply csSup_le hRne
      intro x hx
      obtain ⟨q, rfl⟩ := hx
      exact le_csSup hSbdd ⟨(q : ℝ), q.2, rfl⟩
  rw [taggedFragmentLength_eq_sSup_strictlyHigher]
  exact hsup

/-- Capping rational probes at a cutoff no lower than the level still recovers the exact
tagged-fragment length as their supremum. -/
theorem taggedFragmentLength_eq_sSup_cappedRatAbove (f : C(I, ℝ)) (t : I)
    (h b : ℝ) (hh : 0 ≤ h) (hhb : h ≤ b) :
    taggedFragmentLength f t h = sSup (Set.range fun q : Set.Ici (0 : ℚ) =>
      if h < (q : ℝ) then taggedFragmentLength f t (min (q : ℝ) b) else 0) := by
  let R : Set ℝ := Set.range fun q : {q : ℚ // h < (q : ℝ)} =>
    taggedFragmentLength f t (q : ℝ)
  let S : Set ℝ := Set.range fun q : Set.Ici (0 : ℚ) =>
    if h < (q : ℝ) then taggedFragmentLength f t (min (q : ℝ) b) else 0
  have hQ : Nonempty {q : ℚ // h < (q : ℝ)} := by
    obtain ⟨q, hq, _hq'⟩ := exists_rat_btwn (show h < h + 1 by linarith)
    exact ⟨⟨q, hq⟩⟩
  have hRne : R.Nonempty := by
    rcases hQ with ⟨q⟩
    exact ⟨taggedFragmentLength f t (q : ℝ), ⟨q, rfl⟩⟩
  have hSne : S.Nonempty := by
    obtain ⟨q, hq, _hq'⟩ := exists_rat_btwn (show h < h + 1 by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_trans hh hq.le
    exact ⟨if h < (q : ℝ) then taggedFragmentLength f t (min (q : ℝ) b) else 0,
      ⟨⟨q, hq0⟩, rfl⟩⟩
  have hRbdd : BddAbove R := by
    refine ⟨1, ?_⟩
    rintro x ⟨q, rfl⟩
    exact taggedFragmentLength_le_one f t (q : ℝ)
  have hSbdd : BddAbove S := by
    refine ⟨taggedFragmentLength f t h, ?_⟩
    rintro x ⟨q, rfl⟩
    by_cases hq : h < (q : ℝ)
    · simp only [ite_eq_left hq]
      exact taggedFragmentLength_antitone f t (le_min hq.le hhb)
    · simp [hq, taggedFragmentLength_nonneg]
  have hRleS : sSup R ≤ sSup S := by
    apply csSup_le hRne
    intro x hx
    obtain ⟨q, rfl⟩ := hx
    have hq : h < (q : ℝ) := q.2
    have hq0 : 0 ≤ (q : ℝ) := le_trans hh hq.le
    let q' : Set.Ici (0 : ℚ) := ⟨q, by exact_mod_cast hq0⟩
    by_cases hqb : (q : ℝ) ≤ b
    · have hmin : min (q : ℝ) b = (q : ℝ) := min_eq_left hqb
      have hmem : taggedFragmentLength f t (q : ℝ) ∈ S := by
        dsimp [S]
        refine ⟨q', ?_⟩
        simp [q', hq, hmin]
      exact le_csSup hSbdd hmem
    · have hbq : b < (q : ℝ) := lt_of_not_ge hqb
      have hmin : min (q : ℝ) b = b := min_eq_right hbq.le
      have hle : taggedFragmentLength f t (q : ℝ) ≤ taggedFragmentLength f t b :=
        taggedFragmentLength_antitone f t (le_of_lt hbq)
      apply le_trans hle
      have hmem : taggedFragmentLength f t b ∈ S := by
        dsimp [S]
        refine ⟨q', ?_⟩
        simp [q', hq, hmin]
      exact le_csSup hSbdd hmem
  have hF : taggedFragmentLength f t h = sSup R := by
    rw [taggedFragmentLength_eq_iSup_ratAbove]
  have hSle : sSup S ≤ taggedFragmentLength f t h := by
    apply csSup_le hSne
    intro x hx
    obtain ⟨q, rfl⟩ := hx
    by_cases hq : h < (q : ℝ)
    · simp only [ite_eq_left hq]
      exact taggedFragmentLength_antitone f t (le_min hq.le hhb)
    · simp [hq, taggedFragmentLength_nonneg]
  apply le_antisymm
  · calc
      taggedFragmentLength f t h = sSup R := hF
      _ ≤ sSup S := hRleS
  · exact hSle

/-- For a nonempty bounded real family, taking its supremum after coercion to `EReal` gives
the coercion of its real supremum. -/
theorem ereal_iSup_coe_eq_coe_sSup {ι : Type*} (f : ι → ℝ)
    (hne : (Set.range f).Nonempty) (hbdd : BddAbove (Set.range f)) :
    (⨆ i, (f i : EReal)) = ((sSup (Set.range f) : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨i, rfl⟩)
  · apply EReal.le_of_forall_lt_ratCast_imp_le
    intro q hq
    apply EReal.coe_le_coe_iff.mpr
    apply csSup_le hne
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    have hfi : (f i : EReal) ≤ ⨆ i, (f i : EReal) := le_iSup (fun i => (f i : EReal)) i
    exact (EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hfi hq)).le

/-- For a nonempty bounded-below real family, taking its infimum after coercion to `EReal`
gives the coercion of its real infimum. -/
theorem ereal_iInf_coe_eq_coe_sInf {ι : Type*} (f : ι → ℝ)
    (hne : (Set.range f).Nonempty) (hbdd : BddBelow (Set.range f)) :
    (⨅ i, (f i : EReal)) = ((sInf (Set.range f) : ℝ) : EReal) := by
  apply le_antisymm
  · apply EReal.le_of_forall_ratCast_lt_imp_le
    intro q hq
    apply EReal.coe_le_coe_iff.mpr
    apply le_csInf hne
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact (EReal.coe_lt_coe_iff.mp
      (lt_of_lt_of_le hq (iInf_le (fun i => (f i : EReal)) i))).le
  · apply le_iInf
    intro i
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨i, rfl⟩)

/-- On a recorded minimum witness below the cutoff, the measurable right-probe observable
equals the actual tagged-fragment length at that minimum. -/
theorem branchingPast_rightLengthObservable_value {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ))
    (j : ℕ) (i : Fin k) (ω : Ω) (m : I)
    (hmin : IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m)
    (hbelow : e ω m ≤ (b : ℝ)) (hnonneg : 0 ≤ e ω m) :
    (⨆ q : Set.Ici (0 : ℚ),
      if ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
            (((q : ℚ) : ℝ) : EReal) then
        (taggedFragmentLength (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
      else 0) = (taggedFragmentLength (e ω) (U i ω) (e ω m) : EReal) := by
  let h : ℝ := e ω m
  let g : Set.Ici (0 : ℚ) → ℝ := fun q =>
    if h < (q : ℝ) then taggedFragmentLength (e ω) (U i ω) (min (q : ℝ) (b : ℝ)) else 0
  have hval : ratIntervalMinimumValue j
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (h : EReal) := by
    exact ratIntervalMinimumValue_truncation_eq hmin hbelow
  have hsame : (⨆ q : Set.Ici (0 : ℚ),
      if ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
            (((q : ℚ) : ℝ) : EReal) then
        (taggedFragmentLength (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
      else 0) = ⨆ q, (g q : EReal) := by
    congr 1
    funext q
    by_cases hq : h < (q : ℝ)
    · simp [g, hval, hq, EReal.coe_lt_coe_iff]
    · simp [g, hval, hq, EReal.coe_lt_coe_iff]
  have hrange_ne : (Set.range g).Nonempty := by
    obtain ⟨q, hq, _hq'⟩ := exists_rat_btwn (show h < h + 1 by linarith)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_trans hnonneg hq.le
    refine ⟨g ⟨q, hq0⟩, ⟨⟨q, hq0⟩, rfl⟩⟩
  have hrange_bdd : BddAbove (Set.range g) := by
    refine ⟨taggedFragmentLength (e ω) (U i ω) h, ?_⟩
    rintro x ⟨q, rfl⟩
    by_cases hq : h < (q : ℝ)
    · simp only [g, ite_eq_left hq]
      exact taggedFragmentLength_antitone (e ω) (U i ω)
        (le_min hq.le (by simpa [h] using hbelow))
    · simp [g, hq, taggedFragmentLength_nonneg]
  rw [hsame, ereal_iSup_coe_eq_coe_sSup g hrange_ne hrange_bdd]
  rw [taggedFragmentLength_eq_sSup_cappedRatAbove (e ω) (U i ω) h (b : ℝ)
    (by simpa [h] using hnonneg) (by simpa [h] using hbelow)]

/-- For nonnegative paths and interior tags, negative rational probes contribute only the
neutral value one to the left-length infimum. -/
theorem taggedFragmentLengthLeft_eq_nonnegRationalInf (f : C(I, ℝ)) (t : I) (h : ℝ)
    (hh : 0 ≤ h) (ht : t ∈ Set.Ioo (0 : I) 1) (hf : ∀ x : I, 0 ≤ f x) :
    taggedFragmentLengthLeft f t h =
      ⨅ q : Set.Ici (0 : ℚ),
        if (q : ℚ) < h then taggedFragmentLength f t q else 1 := by
  let g : ℚ → ℝ := fun q => if (q : ℝ) < h then taggedFragmentLength f t q else 1
  have hfull := taggedFragmentLengthLeft_eq_rationalInf f t h
  have hfull' : taggedFragmentLengthLeft f t h = ⨅ q : ℚ, g q := by
    simpa [g] using hfull
  have hleone (q : ℚ) : g q ≤ 1 := by
    dsimp [g]
    split_ifs
    · exact taggedFragmentLength_le_one f t q
    · exact le_rfl
  have hg_nonneg (q : ℚ) : 0 ≤ g q := by
    dsimp [g]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · positivity
  have hGbound : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro x ⟨q, rfl⟩
    exact hg_nonneg q
  have hSubbound : BddBelow (Set.range fun q : Set.Ici (0 : ℚ) => g q.1) := by
    refine ⟨0, ?_⟩
    rintro x ⟨q, rfl⟩
    exact hg_nonneg q.1
  rw [hfull']
  change (⨅ q : ℚ, g q) = ⨅ q : Set.Ici (0 : ℚ), g q.1
  apply le_antisymm
  · apply le_ciInf
    intro q
    exact ciInf_le hGbound q.1
  · apply le_ciInf
    intro q
    by_cases hq : (q : ℚ) < 0
    · have hterm : g q = 1 := by
        have hqreal : ((q : ℚ) : ℝ) < 0 := by exact_mod_cast hq
        have hqheight : ((q : ℚ) : ℝ) < h := lt_of_lt_of_le hqreal hh
        have hneg := taggedFragmentLength_eq_one_of_nonneg_of_negLevel
          f t (q : ℚ) ht hf hqreal
        simp [g, hqheight, hneg]
      rw [hterm]
      exact (ciInf_le hSubbound ⟨(0 : ℚ), by norm_num⟩).trans (hleone 0)
    · exact ciInf_le hSubbound ⟨q, le_of_not_gt hq⟩

/-- On a recorded minimum witness below the cutoff, the measurable left-probe observable
equals the actual left tagged-fragment length, for a nonnegative path and an interior tag. -/
theorem branchingPast_leftLengthObservable_value {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (U : Fin k → Ω → I)
    (b : Set.Ici (0 : ℝ)) (j : ℕ) (i : Fin k) (ω : Ω) (m : I)
    (hmin : IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m)
    (hbelow : e ω m ≤ (b : ℝ)) (hnonneg : 0 ≤ e ω m)
    (ht : U i ω ∈ Set.Ioo (0 : I) 1) (hf : ∀ x : I, 0 ≤ e ω x) :
    (⨅ q : Set.Ici (0 : ℚ),
      if (((q : ℚ) : ℝ) : EReal) < ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ then
        (taggedFragmentLength (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
      else 1) =
      (taggedFragmentLengthLeft (e ω) (U i ω) (e ω m) : EReal) := by
  let h : ℝ := e ω m
  let g : Set.Ici (0 : ℚ) → ℝ := fun q =>
    if (q : ℚ) < h then taggedFragmentLength (e ω) (U i ω) (q : ℚ) else 1
  have hval : ratIntervalMinimumValue j
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (h : EReal) := by
    exact ratIntervalMinimumValue_truncation_eq hmin hbelow
  have hsame : (⨅ q : Set.Ici (0 : ℚ),
      if (((q : ℚ) : ℝ) : EReal) < ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ then
        (taggedFragmentLength (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
      else 1) = ⨅ q, (g q : EReal) := by
    congr 1
    funext q
    by_cases hq : (q : ℚ) < h
    · have hqcut : ((q : ℚ) : ℝ) ≤ (b : ℝ) := by
        exact le_trans (by exact_mod_cast hq.le) hbelow
      simp [g, hval, hq, EReal.coe_lt_coe_iff, min_eq_left hqcut]
    · simp [g, hval, hq, EReal.coe_lt_coe_iff]
  have hne : (Set.range g).Nonempty := by
    exact ⟨g ⟨0, by norm_num⟩, ⟨⟨0, by norm_num⟩, rfl⟩⟩
  have hbelowG : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro x ⟨q, rfl⟩
    by_cases hq : (q : ℚ) < h
    · simp only [g, ite_eq_left hq]
      exact ENNReal.toReal_nonneg
    · simp [g, hq]
  have hreal : taggedFragmentLengthLeft (e ω) (U i ω) h = sInf (Set.range g) := by
    rw [sInf_range]
    simpa [g, h] using taggedFragmentLengthLeft_eq_nonnegRationalInf
      (e ω) (U i ω) h hnonneg ht hf
  rw [hsame, ereal_iInf_coe_eq_coe_sInf g hne hbelowG]
  exact congrArg (fun x : ℝ => (x : EReal)) hreal.symm


end LISPowerLaw.Proofs.ChildLaw

end
