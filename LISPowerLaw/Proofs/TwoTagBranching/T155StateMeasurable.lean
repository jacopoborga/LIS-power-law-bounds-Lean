module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Stopping
public import LISPowerLaw.Proofs.CellMeasurability.MinSign

/-! Measurability of the full-cell sign relation as a function of path and signs. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.CellMeasurability
open scoped unitInterval ENNReal NNReal

/-- At height zero on the full interval, the rescaled child path is the original path. -/
theorem subExcursion_fullInterval_zero (f : C(I, ℝ)) :
    subExcursion f 0 1 zero_lt_one 0 = (fun u : I => f u) := by
  funext u
  simp [subExcursion]

/-- On the full interval, a cell-relation coordinate is equivalent to a unique rational
minimizer whose parent minimum has the specified sign. -/
theorem cellSignRelation_fullInterval_iff
    (f : C(I, ℝ)) (s : ℕ → Sign) (j : ℕ) (sg : Sign) :
    cellSignRelation f s 0 1 zero_lt_one 0 j sg ↔
      ∃ u : I, u ∈ Set.Ioo (0 : I) 1 ∧
        IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 u ∧ MinSign f s u sg := by
  constructor
  · rintro ⟨u, m, hu, hchild, hscale, hsign⟩
    have hchild' : IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 u := by
      simpa only [subExcursion_fullInterval_zero] using hchild
    have hm : m = u := by
      apply Subtype.ext
      simpa using hscale
    subst m
    exact ⟨u, hu, hchild', hsign⟩
  · rintro ⟨u, hu, hchild, hsign⟩
    refine ⟨u, u, hu, ?_, ?_, hsign⟩
    · simpa only [subExcursion_fullInterval_zero] using hchild
    · simp

/-- Each coordinate of the full-cell sign relation is a measurable set in path/sign space. -/
theorem measurableSet_cellSignRelation_full_coordinate (j : ℕ) (sg : Sign) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) |
      cellSignRelation z.1 z.2 0 1 zero_lt_one 0 j sg} := by
  let M : C(I, ℝ) → I := Classical.choose (exists_measurable_ratIntervalMin j)
  have hM : Measurable M := (Classical.choose_spec
    (exists_measurable_ratIntervalMin j)).1
  have hrepr : {z : C(I, ℝ) × (ℕ → Sign) |
      cellSignRelation z.1 z.2 0 1 zero_lt_one 0 j sg} =
      {z | IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (M z.1) ∧
        M z.1 ∈ Set.Ioo (0 : I) 1 ∧ MinSign z.1 z.2 (M z.1) sg} := by
    ext z
    apply (cellSignRelation_fullInterval_iff z.1 z.2 j sg).trans
    constructor
    · rintro ⟨u, hu, hmin, hsign⟩
      have hMu : M z.1 = u :=
        (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 z.1 u hmin
      simpa [hMu] using ⟨hmin, hu, hsign⟩
    · rintro ⟨hmin, hu, hsign⟩
      exact ⟨M z.1, hu, hmin, hsign⟩
  rw [hrepr]
  have hmin : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) |
      IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (M z.1)} := by
    exact measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk
      (hM.comp measurable_fst))
  have hu : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) | M z.1 ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_Ioo.preimage (hM.comp measurable_fst)
  have hs : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) | MinSign z.1 z.2 (M z.1) sg} := by
    exact measurableSet_minSign sg |>.preimage
      (measurable_fst.prodMk (measurable_snd.prodMk (hM.comp measurable_fst)))
  exact hmin.inter (hu.inter hs)

/-- The full-cell sign relation is jointly measurable in a continuous path and its sign sequence. -/
theorem measurable_cellSignRelation_full :
    Measurable (fun z : C(I, ℝ) × (ℕ → Sign) =>
      cellSignRelation z.1 z.2 0 1 zero_lt_one 0) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro sg
  exact measurableSet_setOfPred.mp (measurableSet_cellSignRelation_full_coordinate j sg)

/-- The map to the full-cell state used by T128 is measurable on continuous-path/sign space. -/
theorem measurable_fullCellState :
    Measurable (fun z : C(I, ℝ) × (ℕ → Sign) =>
      ((fun t => z.1 t : I → ℝ), cellSignRelation z.1 z.2 0 1 zero_lt_one 0)) := by
  have hpath : Measurable (fun z : C(I, ℝ) × (ℕ → Sign) =>
      (fun t => z.1 t : I → ℝ)) := by
    apply Measurable.of_eval
    intro t
    exact continuous_eval.measurable.comp (measurable_fst.prodMk measurable_const)
  exact hpath.prodMk measurable_cellSignRelation_full

/-- A measurable random continuous path and an a.e. measurable sign sequence give an a.e.
measurable full-cell state. -/
theorem aemeasurable_t155_randomFullCellState
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (he : Measurable e) (hs : AEMeasurable s P) :
    AEMeasurable (fun ω =>
      ((fun t => e ω t : I → ℝ), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) P := by
  exact (measurable_fullCellState.comp_aemeasurable (he.aemeasurable.prodMk hs))
/-- Independence from the raw path/sign variable passes to the continuous-path full-cell state,
because its generated sigma-algebra is contained in the raw path/sign sigma-algebra. -/
theorem indepFun_t155_fullCellState_of_raw_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hRaw : IndepFun U (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) :
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ),
      cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) U P := by
  let X : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  let mRaw : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  have hX : Measurable[mRaw] X := measurable_iff_comap_le.mpr le_rfl
  have heval : ∀ t : I, Measurable[mRaw] fun ω => e ω t := by
    intro t
    change Measurable[mRaw] fun ω => (X ω).1 t
    exact (measurable_pi_apply t).comp (measurable_fst.comp hX)
  have he : Measurable[mRaw] e := ContinuousMap.measurable_iff_eval.mpr heval
  have hs : Measurable[mRaw] s := measurable_snd.comp hX
  have hpair : Measurable[mRaw] (fun ω => (e ω, s ω)) := he.prodMk hs
  have hfull : Measurable[mRaw] (fun ω => ((fun t => e ω t : I → ℝ),
      cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) :=
    measurable_fullCellState.comp hpair
  have hle : (MeasurableSpace.prod inferInstance inferInstance).comap
      (fun ω => ((fun t => e ω t : I → ℝ),
        cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) ≤ mRaw := hfull.comap_le
  have hindep := (IndepFun_iff_Indep U X P).mp hRaw
  have hindep' := indep_of_indep_of_le_right hindep hle
  exact ((IndepFun_iff_Indep U (fun ω => ((fun t => e ω t : I → ℝ),
    cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) P).mpr hindep').symm

end LISPowerLaw.Proofs.TwoTagBranching

end
