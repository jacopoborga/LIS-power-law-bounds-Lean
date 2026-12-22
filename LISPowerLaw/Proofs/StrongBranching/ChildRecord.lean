module

public import LISPowerLaw.Proofs.Branching.FixedHeight
public import LISPowerLaw.Proofs.StrongBranching.DyadicChildTag
public import LISPowerLaw.Proofs.StrongBranching.LiveTag
public import LISPowerLaw.Proofs.StrongBranching.ChildConvergence

/-! Continuous paths and Boolean sign coordinates give a metrizable realization of
the child records. Only existing minimum witnesses are needed for persistence. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open Branching Classical

noncomputable section

abbrev Record := SignedPath × ℝ
abbrev PathRecord := (C(I, ℝ) × (ℕ → Sign → Bool)) × ℝ

/-- The record used by the gate, including its default off the live event. -/
def childRecord (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) : Record :=
  if hab : sInf (taggedCell f t h) < sSup (taggedCell f t h) then
    cellChild f s _ _ hab h t else ((0, fun _ _ => False), 0)

theorem measurable_childRecord (h : ℝ) :
    Measurable (fun x : (C(I, ℝ) × I) × Marks => childRecord x.1.1 x.2 x.1.2 h) := by
  have he := meas_ends (X := (C(I, ℝ) × I) × Marks) measurable_fst.fst measurable_fst.snd h
  have hmeas := (meas_state (X := (C(I, ℝ) × I) × Marks)
    measurable_fst.fst measurable_snd measurable_fst.snd h).prodMk
    (meas_pos measurable_fst.fst measurable_fst.snd h)
  convert
    (Measurable.ite (measurableSet_lt he.fst he.snd) hmeas
      (measurable_const (a := (((0, fun _ _ => False), 0) : Record)))) using 1
  funext x
  change childRecord x.1.1 x.2 x.1.2 h = if (ends x.1.1 x.1.2 h).1 < (ends x.1.1 x.1.2 h).2
    then (state x.1.1 x.2 x.1.2 h, pos x.1.1 x.1.2 h) else _
  unfold childRecord state
  change (if hab : (ends x.1.1 x.1.2 h).1 < (ends x.1.1 x.1.2 h).2 then
    cellChild x.1.1 x.2 _ _ hab h x.1.2 else _) = _
  split_ifs <;> rfl

/-- Factor the identity on continuous paths through the product-measurable evaluations. -/
theorem exists_pathReader :
    ∃ r : (I → ℝ) → C(I, ℝ), Measurable r ∧ ∀ f : C(I, ℝ), r f = f := by
  let c := fun f : C(I, ℝ) => (f : I → ℝ)
  have hm : Measurable[MeasurableSpace.comap c inferInstance] (id : C(I, ℝ) → C(I, ℝ)) := by
    have he : MeasurableSpace.comap c inferInstance = (inferInstance : MeasurableSpace C(I, ℝ)) := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp [MeasurableSpace.pi, c, MeasurableSpace.comap_iSup, Function.comp_def]
    rw [he]
    exact measurable_id
  obtain ⟨r, hr, he⟩ := hm.exists_eq_measurable_comp
  exact ⟨r, hr, fun f => (congrFun he f).symm⟩

def readPath := exists_pathReader.choose

theorem measurable_readPath : Measurable readPath := exists_pathReader.choose_spec.1

theorem readPath_coe (f : C(I, ℝ)) : readPath f = f := exists_pathReader.choose_spec.2 f

def encodeRecord (x : Record) : PathRecord :=
  ((readPath x.1.1, fun j sg => decide (x.1.2 j sg)), x.2)

def decodeRecord (x : PathRecord) : Record :=
  ((x.1.1, fun j sg => x.1.2 j sg = true), x.2)

theorem measurable_encodeRecord : Measurable encodeRecord := by
  refine ((measurable_readPath.comp measurable_fst.fst).prodMk
    (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun sg => ?_)).prodMk measurable_snd
  exact (measurable_of_countable (fun p : Prop => decide p)).comp
    ((measurable_pi_apply sg).comp ((measurable_pi_apply j).comp measurable_fst.snd))

theorem measurable_decodeRecord : Measurable decodeRecord := by
  refine (Measurable.prodMk (measurable_pi_iff.mpr fun t =>
    (continuous_eval_const t).measurable.comp measurable_fst.fst)
    (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun sg => ?_)).prodMk measurable_snd
  exact (measurable_of_countable (fun b : Bool => b = true)).comp
    ((measurable_pi_apply sg).comp ((measurable_pi_apply j).comp measurable_fst.snd))

theorem readPath_child (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h)) :
    readPath (childRecord f s t h).1.1 = subPath f _ _ hw h := by
  rw [childRecord, dite_eq_left hw]
  exact readPath_coe (subPath f _ _ hw h)

theorem decode_encode_child (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) :
    decodeRecord (encodeRecord (childRecord f s t h)) = childRecord f s t h := by
  have hc : Continuous (childRecord f s t h).1.1 := by
    unfold childRecord
    split
    next hw => exact continuous_subExcursion_path _ _ _ hw _
    · exact continuous_const
  have he := readPath_coe ⟨_, hc⟩
  change readPath (childRecord f s t h).1.1 = _ at he
  simp [decodeRecord, encodeRecord, he]

/-- A probe is active precisely when its closed interval has a strict interior minimizer. -/
def activeProbe (j : ℕ) : Set C(I, ℝ) := {g |
  ratIntervalMinimumSelector j g ∈ Set.Ioo (0 : I) 1 ∧
  IsUniqueMinOn g (ratInterval j).1 (ratInterval j).2 (ratIntervalMinimumSelector j g)}

theorem measurableSet_activeProbe (j : ℕ) : MeasurableSet (activeProbe j) :=
  meas_selected measurable_id j

theorem activeProbe_iff_sign (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ)
    (hr : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h)) (j : ℕ) :
    readPath (childRecord f s t h).1.1 ∈ activeProbe j ↔
      ∃ sg, (childRecord f s t h).1.2 j sg := by
  rw [readPath_child f s t h hw, childRecord, dite_eq_left hw]
  constructor
  · rintro ⟨hu, hm⟩
    exact exists_cellSignRelation_of_childUnique hw h hu hm hr
  · rintro ⟨sg, u, m, hu, hm, _⟩
    have he := (choose_spec (CellMeasurability.exists_measurable_ratIntervalMin j)).2.2
      (subPath f _ _ hw h) u hm
    unfold activeProbe
    simp only [Set.mem_ofPred_eq, ratIntervalMinimumSelector, he]
    exact ⟨hu, hm⟩

theorem child_sign_unique (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ)
    (j : ℕ) (a b : Sign) (ha : (childRecord f s t h).1.2 j a)
    (hb : (childRecord f s t h).1.2 j b) : a = b := by
  unfold childRecord at ha hb
  split at ha
  next hw =>
    rw [dite_eq_left hw] at hb
    exact cellSignRelation_sign_unique f s _ _ hw h j a b ha hb
  next => exact False.elim ha

theorem tendsto_child_path (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h)) :
    Tendsto (fun n => readPath (childRecord f s t (dyadicCeiling h n)).1.1) atTop
      (𝓝 (readPath (childRecord f s t h).1.1)) := by
  rw [readPath_child f s t h hw, ContinuousMap.tendsto_iff_tendstoUniformly]
  refine (tendstoUniformly_congr ?_).mp (tendstoUniformly_dyadicCellChild f t h hh hw)
  filter_upwards [eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hw] with n hn
  funext u
  rw [readPath_child _ _ _ _ hn, dite_eq_left hn]
  rfl

theorem tendsto_child_position (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h)) :
    Tendsto (fun n => (childRecord f s t (dyadicCeiling h n)).2) atTop
      (𝓝 (childRecord f s t h).2) := by
  rw [childRecord, dite_eq_left hw]
  apply (tendsto_dyadicCell_childTag f t h hh hw).congr'
  filter_upwards [eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hw] with n hn
  rw [childRecord, dite_eq_left hn, ite_eq_left hn]
  rfl

theorem eventually_child_sign (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h)) (j : ℕ) (sg : Sign)
    (hs : (childRecord f s t h).1.2 j sg) :
    ∀ᶠ n in atTop, (childRecord f s t (dyadicCeiling h n)).1.2 j sg := by
  rw [childRecord, dite_eq_left hw] at hs
  have hev := eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hshift := tendsto_add_atTop_nat N
  have hstable := eventually_cellSignRelation_of_endpoint_tendsto f s _ _ hw
    (fun n => sInf (taggedCell f t (dyadicCeiling h (n + N))))
    (fun n => sSup (taggedCell f t (dyadicCeiling h (n + N))))
    ((tendsto_sInf_taggedCell_dyadicCeiling f t h hh).comp hshift)
    ((tendsto_sSup_taggedCell_dyadicCeiling f t h hh).comp hshift)
    (fun n => hN _ (Nat.le_add_left N n)) h (fun n => dyadicCeiling h (n + N)) j sg hs
  rw [← map_add_atTop_eq_nat N, eventually_map]
  filter_upwards [hstable] with n hn
  rw [childRecord, dite_eq_left (hN _ (Nat.le_add_left N n))]
  exact hn

theorem eventually_activeProbe (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hr : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h)) (j : ℕ)
    (ha : readPath (childRecord f s t h).1.1 ∈ activeProbe j) :
    ∀ᶠ n in atTop, readPath (childRecord f s t (dyadicCeiling h n)).1.1 ∈ activeProbe j := by
  obtain ⟨sg, hsg⟩ := (activeProbe_iff_sign f s t h hr hw j).mp ha
  filter_upwards [eventually_child_sign f s t h hh hw j sg hsg,
    eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hw] with n hn hwidth
  exact (activeProbe_iff_sign f s t _ hr hwidth j).mpr ⟨sg, hn⟩

/-- Once no new probe survives along the chosen subsequence, persistence and uniqueness
give eventual equality of each sign coordinate. -/
theorem tendsto_encoded_child (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hr : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hw : sInf (taggedCell f t h) < sSup (taggedCell f t h))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hactive : ∀ j, ∀ᶠ n in atTop,
      readPath (childRecord f s t (dyadicCeiling h (u n))).1.1 ∈ activeProbe j →
      readPath (childRecord f s t h).1.1 ∈ activeProbe j) :
    Tendsto (fun n => encodeRecord (childRecord f s t (dyadicCeiling h (u n))))
      atTop (𝓝 (encodeRecord (childRecord f s t h))) := by
  refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds
    ((tendsto_child_path f s t h hh hw).comp hu) ?_)
    ((tendsto_child_position f s t h hh hw).comp hu)
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun sg => ?_
  apply tendsto_const_nhds.congr'
  by_cases ha : readPath (childRecord f s t h).1.1 ∈ activeProbe j
  · obtain ⟨a, ha⟩ := (activeProbe_iff_sign f s t h hr hw j).mp ha
    filter_upwards [hu.eventually (eventually_child_sign f s t h hh hw j a ha)] with n hn
    have he : (childRecord f s t h).1.2 j sg ↔
        (childRecord f s t (dyadicCeiling h (u n))).1.2 j sg := by
      constructor
      · intro hs
        rw [child_sign_unique _ _ _ _ _ _ _ hs ha]
        exact hn
      · intro hs
        rw [child_sign_unique _ _ _ _ _ _ _ hs hn]
        exact ha
    simp only [he]
  · filter_upwards [hactive j,
      hu.eventually (eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hw)] with n hn hnw
    have h1 : ¬ (childRecord f s t h).1.2 j sg :=
      fun hs => ha ((activeProbe_iff_sign f s t h hr hw j).mpr ⟨sg, hs⟩)
    have h2 : ¬ (childRecord f s t (dyadicCeiling h (u n))).1.2 j sg :=
      fun hs => ha (hn ((activeProbe_iff_sign f s t _ hr hnw j).mpr ⟨sg, hs⟩))
    simp only [h1, h2]

end

end LISPowerLaw.Proofs.StrongBranching

end
