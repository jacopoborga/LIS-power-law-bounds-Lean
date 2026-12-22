module

public import LISPowerLaw.Proofs.TwoTagBranching.T155BranchingSubset
public import LISPowerLaw.Proofs.CellMeasurability.Minima
public import LISPowerLaw.Proofs.CellMeasurability.MinSign

/-! Measurability of the rescaled child state under measurable random interval data. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.CellMeasurability
open scoped unitInterval ENNReal NNReal

private theorem measurableSet_cellSignRelation_coordinate_of_measurable_params
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (a c : Ω → I) (h : Ω → ℝ)
    (K : Ω → C(I, ℝ))
    (he : Measurable e) (hs : Measurable s) (ha : Measurable a) (hc : Measurable c)
    (hhac : ∀ ω, a ω < c ω) (hK : Measurable K)
    (hKeq : ∀ ω, (K ω : I → ℝ) =
      subExcursion (e ω) (a ω) (c ω) (hhac ω) (h ω))
    (j : ℕ) (sg : Sign) :
    MeasurableSet {ω | cellSignRelation (e ω) (s ω) (a ω) (c ω) (hhac ω)
      (h ω) j sg} := by
  classical
  let M : C(I, ℝ) → I := Classical.choose (exists_measurable_ratIntervalMin j)
  have hM : Measurable M := (Classical.choose_spec
    (exists_measurable_ratIntervalMin j)).1
  let u : Ω → I := fun ω => M (K ω)
  have hu : Measurable u := hM.comp hK
  let m : Ω → I := fun ω => ⟨
    (1 - (u ω : ℝ)) * (a ω : ℝ) + (u ω : ℝ) * (c ω : ℝ), by
      have ha0 := (a ω).property.1
      have ha1 := (a ω).property.2
      have hc0 := (c ω).property.1
      have hc1 := (c ω).property.2
      have hu0 := (u ω).property.1
      have hu1 := (u ω).property.2
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) ha0,
          mul_nonneg hu0 hc0]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr ha1),
          mul_nonneg hu0 (sub_nonneg.mpr hc1)]⟩
  have hm : Measurable m := by
    apply Measurable.subtype_mk
    fun_prop
  have hrepr :
      {ω | cellSignRelation (e ω) (s ω) (a ω) (c ω) (hhac ω) (h ω) j sg} =
      {ω | IsUniqueMinOn (K ω) (ratInterval j).1 (ratInterval j).2 (u ω) ∧
        u ω ∈ Set.Ioo (0 : I) 1 ∧ MinSign (e ω) (s ω) (m ω) sg} := by
    ext ω
    constructor
    · rintro ⟨v, z, hv, hmin, hz, hsign⟩
      have hKu : K ω = subExcursion (e ω) (a ω) (c ω) (hhac ω) (h ω) := by
        exact hKeq ω
      have hmin' : IsUniqueMinOn (K ω) (ratInterval j).1 (ratInterval j).2 v := by
        simpa only [hKu] using hmin
      have huEq : u ω = v :=
        (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 _ _ hmin'
      have hzEq : z = m ω := by
        apply Subtype.ext
        rw [hz]
        change (1 - (v : ℝ)) * (a ω : ℝ) + (v : ℝ) * (c ω : ℝ) =
          (1 - (u ω : ℝ)) * (a ω : ℝ) + (u ω : ℝ) * (c ω : ℝ)
        rw [← huEq]
      subst z
      have hminU : IsUniqueMinOn (K ω) (ratInterval j).1 (ratInterval j).2 (u ω) := by
        simpa only [← huEq] using hmin'
      exact ⟨hminU, by simpa [huEq] using hv, hsign⟩
    · rintro ⟨hmin, huIoo, hsign⟩
      have hKu : K ω = subExcursion (e ω) (a ω) (c ω) (hhac ω) (h ω) := by
        exact hKeq ω
      have hmin' : IsUniqueMinOn (subExcursion (e ω) (a ω) (c ω) (hhac ω) (h ω))
          (ratInterval j).1 (ratInterval j).2 (u ω) := by
        rw [hKu] at hmin
        exact hmin
      have hz : (m ω : ℝ) =
          (1 - (u ω : ℝ)) * (a ω : ℝ) + (u ω : ℝ) * (c ω : ℝ) := rfl
      exact ⟨u ω, m ω, huIoo, hmin', hz, hsign⟩
  rw [hrepr]
  have hminSet : MeasurableSet {ω |
      IsUniqueMinOn (K ω) (ratInterval j).1 (ratInterval j).2 (u ω)} := by
    exact (measurableSet_uniqueMinOn_joint _ _).preimage (hK.prodMk hu)
  have huSet : MeasurableSet {ω | u ω ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_Ioo.preimage hu
  have hsSet : MeasurableSet {ω | MinSign (e ω) (s ω) (m ω) sg} := by
    exact measurableSet_minSign sg |>.preimage (he.prodMk (hs.prodMk hm))
  exact hminSet.inter (huSet.inter hsSet)

/-- A measurable random continuous path, sign sequence, and child interval give a measurable
`cellSignRelation` on the rescaled child. -/
theorem measurable_cellSignRelation_random_child
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (a c : Ω → I) (h : Ω → ℝ)
    (he : Measurable e) (hs : Measurable s) (ha : Measurable a) (hc : Measurable c)
    (hh : Measurable h) (hac : ∀ ω, a ω < c ω) :
    Measurable (fun ω => cellSignRelation (e ω) (s ω) (a ω) (c ω) (hac ω) (h ω)) := by
  classical
  let K : Ω → C(I, ℝ) := fun ω => ⟨subExcursion (e ω) (a ω) (c ω) (hac ω) (h ω), by
    let arg : I → I := fun t =>
        (⟨(1 - (t : ℝ)) * (a ω : ℝ) + (t : ℝ) * (c ω : ℝ), by
          have ha0 := (a ω).property.1
          have ha1 := (a ω).property.2
          have hc0 := (c ω).property.1
          have hc1 := (c ω).property.2
          have ht0 := t.property.1
          have ht1 := t.property.2
          constructor
          · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ha0,
              mul_nonneg ht0 hc0]
          · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha1),
              mul_nonneg ht0 (sub_nonneg.mpr hc1)]⟩ : I)
    have harg : Continuous arg := by
      exact Continuous.subtype_mk (by fun_prop) (by
        intro t
        simp only [Set.mem_Icc]
        constructor
        · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (a ω).property.1,
            mul_nonneg t.property.1 (c ω).property.1]
        · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2)
              (sub_nonneg.mpr (a ω).property.2),
            mul_nonneg t.property.1 (sub_nonneg.mpr (c ω).property.2)])
    have heval : Continuous fun t : I => e ω (arg t) :=
      continuous_eval.comp (continuous_const.prodMk harg)
    change Continuous (fun t : I => (e ω (arg t) - h ω) /
      Real.sqrt ((c ω : ℝ) - (a ω : ℝ)))
    exact (heval.sub continuous_const).div_const _
    ⟩
  have hEval : ∀ t : I, Measurable fun ω => K ω t := by
    intro t
    have hargReal : Measurable fun ω =>
        (1 - (t : ℝ)) * (a ω : ℝ) + (t : ℝ) * (c ω : ℝ) := by fun_prop
    let arg : Ω → I := fun ω =>
        ⟨(1 - (t : ℝ)) * (a ω : ℝ) + (t : ℝ) * (c ω : ℝ), by
          have ha0 := (a ω).property.1
          have ha1 := (a ω).property.2
          have hc0 := (c ω).property.1
          have hc1 := (c ω).property.2
          have ht0 := t.property.1
          have ht1 := t.property.2
          constructor
          · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ha0,
              mul_nonneg ht0 hc0]
          · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha1),
              mul_nonneg ht0 (sub_nonneg.mpr hc1)]⟩
    have harg : Measurable arg := by
      apply hargReal.subtype_mk
    have heval : Measurable fun ω => e ω (arg ω) :=
      continuous_eval.measurable.comp (he.prodMk harg)
    change Measurable (fun ω => (e ω (arg ω) - h ω) /
      Real.sqrt ((c ω : ℝ) - (a ω : ℝ)))
    exact (heval.sub hh).div (by fun_prop)
  have hK : Measurable K := ContinuousMap.measurable_iff_eval.mpr hEval
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro sg
  have hm : MeasurableSet {ω | cellSignRelation (e ω) (s ω) (a ω) (c ω)
      (hac ω) (h ω) j sg} := by
    apply measurableSet_cellSignRelation_coordinate_of_measurable_params
      e s a c h K he hs ha hc hac hK
    · intro ω
      rfl
  exact measurableSet_setOfPred.mp hm

/-- The full rescaled child state, including its rescaled tag, is measurable in its parameters. -/
theorem measurable_cellChild_random
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (a c t : Ω → I) (h : Ω → ℝ)
    (he : Measurable e) (hs : Measurable s) (ha : Measurable a) (hc : Measurable c)
    (ht : Measurable t) (hh : Measurable h) (hac : ∀ ω, a ω < c ω) :
    Measurable fun ω =>
      Prod.mk (Prod.mk (fun u : I => subExcursion (e ω) (a ω) (c ω) (hac ω) (h ω) u)
        (cellSignRelation (e ω) (s ω) (a ω) (c ω) (hac ω) (h ω)))
        (((t ω : ℝ) - (a ω : ℝ)) / ((c ω : ℝ) - (a ω : ℝ))) := by
  have hpath : Measurable fun ω =>
      (fun u : I => subExcursion (e ω) (a ω) (c ω) (hac ω) (h ω) u : I → ℝ) := by
    apply measurable_pi_iff.mpr
    intro u
    have hargReal : Measurable fun ω =>
        (1 - (u : ℝ)) * (a ω : ℝ) + (u : ℝ) * (c ω : ℝ) := by fun_prop
    let arg : Ω → I := fun ω =>
        ⟨(1 - (u : ℝ)) * (a ω : ℝ) + (u : ℝ) * (c ω : ℝ), by
          have ha0 := (a ω).property.1
          have ha1 := (a ω).property.2
          have hc0 := (c ω).property.1
          have hc1 := (c ω).property.2
          have hu0 := u.property.1
          have hu1 := u.property.2
          constructor
          · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) ha0,
              mul_nonneg hu0 hc0]
          · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr ha1),
              mul_nonneg hu0 (sub_nonneg.mpr hc1)]⟩
    have harg : Measurable arg := by
      apply hargReal.subtype_mk
    have heval : Measurable fun ω => e ω (arg ω) :=
      continuous_eval.measurable.comp (he.prodMk harg)
    change Measurable (fun ω => (e ω (arg ω) - h ω) /
      Real.sqrt ((c ω : ℝ) - (a ω : ℝ)))
    exact (heval.sub hh).div (by fun_prop)
  have hrel := measurable_cellSignRelation_random_child e s a c h he hs ha hc hh hac
  have htag : Measurable fun ω =>
      ((t ω : ℝ) - (a ω : ℝ)) / ((c ω : ℝ) - (a ω : ℝ)) := by fun_prop
  exact (hpath.prodMk hrel).prodMk htag

/-- The endpoints of the random two-tag stopped cells are ambient measurable for measurable
paths and tags. -/
theorem measurable_t155_twoTagStoppedBarrierHeight
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U V : Ω → I)
    (he : Measurable e) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω => (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) := by
  have hmin := measurable_twoTagIntervalMinimum_comp e U V he hU hV
  have hevalU : Measurable fun ω => e ω (U ω) :=
    continuous_eval.measurable.comp (he.prodMk hU)
  have hevalV : Measurable fun ω => e ω (V ω) :=
    continuous_eval.measurable.comp (he.prodMk hV)
  have hUinter : MeasurableSet {ω | U ω ∈ Set.Ioo (0 : I) 1} :=
    isOpen_Ioo.measurableSet.preimage hU
  have hVinter : MeasurableSet {ω | V ω ∈ Set.Ioo (0 : I) 1} :=
    isOpen_Ioo.measurableSet.preimage hV
  have hUVeq : MeasurableSet {ω | U ω = V ω} :=
    isClosed_diagonal.measurableSet.preimage (hU.prodMk hV)
  let base : Ω → ℝ := fun ω => max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω))
  have hbase : Measurable base := measurable_const.max hmin
  have hUhigh : MeasurableSet {ω | base ω < e ω (U ω)} :=
    measurableSet_lt hbase hevalU
  have hVhigh : MeasurableSet {ω | base ω < e ω (V ω)} :=
    measurableSet_lt hbase hevalV
  let G : Set Ω := {ω | U ω ∈ Set.Ioo (0 : I) 1 ∧ V ω ∈ Set.Ioo (0 : I) 1 ∧
    U ω ≠ V ω ∧ base ω < e ω (U ω) ∧ base ω < e ω (V ω)}
  have hG : MeasurableSet G :=
    hUinter.inter (hVinter.inter (hUVeq.compl.inter (hUhigh.inter hVhigh)))
  have hbar : Measurable (fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)) := by
    have hfinite : Measurable fun ω => (base ω : EReal) :=
      measurable_coe_real_ereal.comp hbase
    change Measurable (fun ω => if ω ∈ G then (base ω : EReal) else ⊤)
    exact Measurable.ite hG hfinite measurable_const
  exact measurable_ereal_toReal.comp hbar

theorem measurable_t155_twoTagStoppedEndpoints
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U V : Ω → I)
    (he : Measurable e) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω =>
      (sInf (taggedCell (e ω) (U ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal),
        sSup (taggedCell (e ω) (U ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal),
        sInf (taggedCell (e ω) (V ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal),
        sSup (taggedCell (e ω) (V ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal))) := by
  have htime : Measurable fun ω => (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal :=
    measurable_t155_twoTagStoppedBarrierHeight e U V he hU hV
  have hparamU : Measurable fun ω : Ω =>
      (e ω, U ω, (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) :=
    he.prodMk (hU.prodMk htime)
  have hparamV : Measurable fun ω : Ω =>
      (e ω, V ω, (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) :=
    he.prodMk (hV.prodMk htime)
  have hUlo := measurable_t155_taggedCell_sInf_joint.comp hparamU
  have hUhi := measurable_t155_taggedCell_sSup_joint.comp hparamU
  have hVlo := measurable_t155_taggedCell_sInf_joint.comp hparamV
  have hVhi := measurable_t155_taggedCell_sSup_joint.comp hparamV
  exact hUlo.prodMk (hUhi.prodMk (hVlo.prodMk hVhi))

/-- The stopped child vector, with a default state for empty cells, is measurable whenever its
random endpoints and all parent data are measurable. -/
theorem measurable_t155_stoppedChildVector
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (a c t : Fin 2 → Ω → I) (h : Ω → ℝ)
    (he : Measurable e) (hs : Measurable s)
    (ha : ∀ i, Measurable (a i)) (hc : ∀ i, Measurable (c i))
    (ht : ∀ i, Measurable (t i)) (hh : Measurable h) :
    Measurable (fun ω i =>
      if hlt : a i ω < c i ω then
        cellChild (e ω) (s ω) (a i ω) (c i ω) hlt (h ω) (t i ω)
      else ((0, fun _ _ => False), 0)) := by
  apply Measurable.of_eval
  intro i
  let good : Set Ω := {ω | a i ω < c i ω}
  let a' : Ω → I := fun ω => if ω ∈ good then a i ω else 0
  let c' : Ω → I := fun ω => if ω ∈ good then c i ω else 1
  have hgood : MeasurableSet good := measurableSet_lt (ha i) (hc i)
  have ha' : Measurable a' := Measurable.ite hgood (ha i) measurable_const
  have hc' : Measurable c' := Measurable.ite hgood (hc i) measurable_const
  have hac' : ∀ ω, a' ω < c' ω := by
    intro ω
    by_cases hω : ω ∈ good
    · have hlt : a i ω < c i ω := by simpa [good] using hω
      simpa [a', c', hω] using hlt
    · simp [a', c', hω]
  let child : Ω → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ := fun ω =>
    cellChild (e ω) (s ω) (a' ω) (c' ω) (hac' ω) (h ω) (t i ω)
  have hchild : Measurable child := measurable_cellChild_random e s a' c' (t i) h
    he hs ha' hc' (ht i) hh hac'
  have hresult : Measurable (fun ω =>
      if ω ∈ good then child ω else ((0, fun _ _ => False), 0)) :=
    Measurable.ite hgood hchild measurable_const
  convert hresult using 1
  funext ω
  by_cases hω : a i ω < c i ω
  · simp [good, a', c', child, hω]
  · simp [good, child, hω]

/-- The pair of actual stopped child states is measurable for a measurable sign version and
measurable tags. -/
theorem measurable_t155_twoTagStoppedChildVector
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he : Measurable e) (hs : Measurable s) (hU : Measurable U) (hV : Measurable V)
    (htime : Measurable fun ω => (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) :
    Measurable (fun ω (i : Fin 2) =>
      if hlt : sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) <
          sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) then
        cellChild (e ω) (s ω)
          (sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal))
          (sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal)) hlt
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal
          (t155PairTags U V i ω)
      else ((0, fun _ _ => False), 0)) := by
  let E : Ω → I × I × I × I := fun ω =>
    (sInf (taggedCell (e ω) (U ω)
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal),
      sSup (taggedCell (e ω) (U ω)
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal),
      sInf (taggedCell (e ω) (V ω)
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal),
      sSup (taggedCell (e ω) (V ω)
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal))
  have hE : Measurable E := by
    simpa [E] using measurable_t155_twoTagStoppedEndpoints e U V he hU hV
  let a : Fin 2 → Ω → I := fun i ω => if i.val = 0 then E ω |>.1 else E ω |>.2.2.1
  let c : Fin 2 → Ω → I := fun i ω => if i.val = 0 then E ω |>.2.1 else E ω |>.2.2.2
  let t : Fin 2 → Ω → I := t155PairTags U V
  have ha : ∀ i, Measurable (a i) := by
    intro i
    fin_cases i
    · change Measurable (fun ω => (E ω).1)
      exact measurable_fst.comp hE
    · change Measurable (fun ω => (E ω).2.2.1)
      exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hE))
  have hc : ∀ i, Measurable (c i) := by
    intro i
    fin_cases i
    · change Measurable (fun ω => (E ω).2.1)
      exact measurable_fst.comp (measurable_snd.comp hE)
    · change Measurable (fun ω => (E ω).2.2.2)
      exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hE))
  have ht : ∀ i, Measurable (t i) := by
    intro i
    fin_cases i
    · change Measurable U
      exact hU
    · change Measurable V
      exact hV
  let M : Ω → Fin 2 → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ := fun ω i =>
    if hlt : a i ω < c i ω then
      cellChild (e ω) (s ω) (a i ω) (c i ω) hlt
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal (t i ω)
    else ((0, fun _ _ => False), 0)
  have hM : Measurable M := by
    simpa [M] using measurable_t155_stoppedChildVector e s a c t
      (fun ω => (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal)
      he hs ha hc ht htime
  have hEq : M = (fun ω i =>
      if hlt : sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) <
          sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) then
        cellChild (e ω) (s ω)
          (sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal))
          (sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal)) hlt
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal (t155PairTags U V i ω)
      else ((0, fun _ _ => False), 0)) := by
    funext ω i
    fin_cases i <;>
      simp [M, a, c, t, E, t155PairTags]
  rw [← hEq]
  exact hM
/-- An almost everywhere measurable sign sequence gives an almost everywhere measurable stopped
child vector; the measurable modification is taken before applying the endpoint construction. -/
theorem aemeasurable_t155_twoTagStoppedChildVector
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : Measurable U) (hV : Measurable V)
    (htime : Measurable fun ω => (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) :
    let Y : Ω → Fin 2 → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ := fun ω i =>
      if hlt : sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) <
          sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) then
        cellChild (e ω) (s ω)
          (sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal))
          (sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal)) hlt
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal (t155PairTags U V i ω)
      else ((0, fun _ _ => False), 0)
    AEMeasurable Y P := by
  dsimp
  let s' : Ω → ℕ → Sign := hs.mk s
  have hs'_meas : Measurable s' := hs.measurable_mk
  have hs_eq : s =ᵐ[P] s' := hs.ae_eq_mk
  have hY : Measurable (fun ω i =>
      if hlt : sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) <
          sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) then
        cellChild (e ω) (s' ω)
          (sInf (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal))
          (sSup (taggedCell (e ω) (t155PairTags U V i ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal)) hlt
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal (t155PairTags U V i ω)
      else ((0, fun _ _ => False), 0)) :=
    measurable_t155_twoTagStoppedChildVector e s' U V he hs'_meas hU hV htime
  apply hY.aemeasurable.congr
  filter_upwards [hs_eq] with ω hω
  funext i
  simp [hω]
end LISPowerLaw.Proofs.TwoTagBranching

end
