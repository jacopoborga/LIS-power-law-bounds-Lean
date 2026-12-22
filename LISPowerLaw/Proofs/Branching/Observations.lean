module

public import LISPowerLaw.Proofs.Branching.ChildEnumerationGoodSet
public import LISPowerLaw.Proofs.Branching.CellConstancy
public import LISPowerLaw.Proofs.CellMeasurability.MinSign
public import LISPowerLaw.Proofs.TagBranching.CellMeasurable
public import LISPowerLaw.Proofs.TagBranching.CellIntervals
public import LISPowerLaw.Proofs.TagBranching.ZeroHeight

/-! Measurable observations of a continuous path, its independent tags and signs. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

abbrev Marks := ℕ → Sign
abbrev SignedPath := (I → ℝ) × (ℕ → Sign → Prop)
abbrev Sample (k : ℕ) := (C(I, ℝ) × (Fin k → I)) × Marks
abbrev Past (k : ℕ) := (I → ℝ) × (ℕ → Sign → Prop) × (Fin k → Set.Ici (0 : ℚ) → I × I)

variable {k : ℕ} {X : Type*} [MeasurableSpace X]

def live (f : C(I, ℝ)) (t : I) (h : ℝ) := t ∈ Set.Ioo (0 : I) 1 ∧ h < f t

theorem meas_live {f : X → C(I, ℝ)} {t : X → I} (hf : Measurable f)
    (ht : Measurable t) (h : ℝ) : MeasurableSet {x | live (f x) (t x) h} :=
  ((measurableSet_Ioo (a := (0 : I)) (b := 1)).preimage ht).inter (measurableSet_lt (measurable_const (a := h))
    (continuous_eval.measurable.comp (hf.prodMk ht)))

def ends (f : C(I, ℝ)) (t : I) (h : ℝ) : I × I :=
  (sInf (cellOf f t h), sSup (cellOf f t h))

theorem meas_ends {f : X → C(I, ℝ)} {t : X → I} (hf : Measurable f)
    (ht : Measurable t) (h : ℝ) : Measurable fun x => ends (f x) (t x) h := by
  let g := fun x => rationalOutsideProxy (f x, t x, h)
  have hg : Measurable g :=
    measurable_rationalOutsideProxy.comp (hf.prodMk (ht.prodMk measurable_const))
  let p := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hp : Measurable p := continuous_projIcc.measurable
  have heq : (fun x => ends (f x) (t x) h) = fun x =>
      if live (f x) (t x) h then (p (g x).1, p (g x).2.1)
      else (sInf (∅ : Set I), sSup (∅ : Set I)) := by
    funext x
    split
    next hx =>
      dsimp only [g]
      rw [rationalOutsideProxy_eq_outside_of_active _ _ _ hx.1 hx.2]
      simp [ends, outside, p, cellLo, cellHi]
    next hx =>
      have he : cellOf (f x) (t x) h = ∅ := cellOf_eq_empty_of_not_superlevel (by
        exact (not_and_or.mp hx).imp_right le_of_not_gt)
      simp [ends, he]
  rw [heq]
  exact Measurable.ite (meas_live hf ht h)
    ((hp.comp hg.fst).prodMk (hp.comp hg.snd.fst)) measurable_const

def low (f : C(I, ℝ)) (s : Marks) (h : ℝ) (j : ℕ) (sg : Sign) :=
  ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
    IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧ f m ≤ h ∧ MinSign f s m sg

def past (h : ℝ) (x : Sample k) : Past k :=
  ((fun t => min (x.1.1 t) h), low x.1.1 x.2 h,
    fun i q => ends x.1.1 (x.1.2 i) (min ((q : ℚ) : ℝ) h))

open CellMeasurability

theorem meas_selector (j : ℕ) : Measurable (ratIntervalMinimumSelector j) :=
  (choose_spec (exists_measurable_ratIntervalMin j)).1

theorem meas_selected {f : X → C(I, ℝ)} (hf : Measurable f) (j : ℕ) :
    MeasurableSet {x | ratIntervalMinimumSelector j (f x) ∈ Set.Ioo (0 : I) 1 ∧
      IsUniqueMinOn (f x) (ratInterval j).1 (ratInterval j).2
        (ratIntervalMinimumSelector j (f x))} :=
  (measurableSet_Ioo.preimage ((meas_selector j).comp hf)).inter
    ((measurableSet_uniqueMinOn_joint _ _).preimage (hf.prodMk ((meas_selector j).comp hf)))

theorem meas_past (h : ℝ) : Measurable (past (k := k) h) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun t =>
    ((continuous_eval_const t).measurable.comp measurable_fst.fst).min measurable_const)
    (Measurable.prodMk ?_ (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
      meas_ends measurable_fst.fst ((measurable_pi_apply i).comp measurable_fst.snd) _))
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun sg =>
    measurableSet_setOfPred.mp ?_
  let m := fun x : Sample k => ratIntervalMinimumSelector j x.1.1
  have hm : Measurable m := (meas_selector j).comp measurable_fst.fst
  have heq : {x : Sample k | low x.1.1 x.2 h j sg} =
      {x | (m x ∈ Set.Ioo (0 : I) 1 ∧
        IsUniqueMinOn x.1.1 (ratInterval j).1 (ratInterval j).2 (m x)) ∧
        x.1.1 (m x) ≤ h ∧ MinSign x.1.1 x.2 (m x) sg} := by
    ext x
    constructor
    · rintro ⟨u, hu, hmin, hl, hs⟩
      have hem : m x = u := (choose_spec (exists_measurable_ratIntervalMin j)).2.2 _ _ hmin
      subst u
      exact ⟨⟨hu,hmin⟩,hl,hs⟩
    · rintro ⟨⟨hu,hmin⟩,hl,hs⟩
      exact ⟨_,hu,hmin,hl,hs⟩
  change MeasurableSet {x : Sample k | low x.1.1 x.2 h j sg}
  rw [heq]
  exact (meas_selected measurable_fst.fst j).inter
    ((measurableSet_le (continuous_eval.measurable.comp (measurable_fst.fst.prodMk hm))
      measurable_const).inter ((measurableSet_minSign sg).preimage
        (measurable_fst.fst.prodMk (measurable_snd.prodMk hm))))

def subPath (f : C(I, ℝ)) (a b : I) (hab : a < b) (h : ℝ) : C(I, ℝ) :=
  ⟨subExcursion f a b hab h, continuous_subExcursion_path f a b hab h⟩

def signed (f : C(I, ℝ)) (s : Marks) (a b : I) (hab : a < b) (h : ℝ) : SignedPath :=
  (subExcursion f a b hab h, cellSignRelation f s a b hab h)

theorem meas_signed {f : X → C(I, ℝ)} {s : X → Marks} {a b : X → I}
    (hf : Measurable f) (hs : Measurable s) (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ x, a x < b x) (h : ℝ) :
    Measurable fun x => signed (f x) (s x) (a x) (b x) (hab x) h := by
  let g := fun x => subPath (f x) (a x) (b x) (hab x) h
  have hg : Measurable g := measurable_subExcursion_path f a b (fun _ => h) hab hf ha hb
    measurable_const
  refine Measurable.prodMk (measurable_pi_iff.mpr fun t =>
    (continuous_eval_const t).measurable.comp hg) (measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun sg => measurableSet_setOfPred.mp ?_)
  let u := fun x => ratIntervalMinimumSelector j (g x)
  let m := fun x => ExcursionRegularity.affineIntervalParam (a x) (b x) (u x)
  have hm : Measurable m := measurable_affineIntervalParam a b u ha hb ((meas_selector j).comp hg)
  convert (meas_selected hg j).inter ((measurableSet_minSign sg).preimage
    (hf.prodMk (hs.prodMk hm))) using 1
  ext x
  constructor
  · rintro ⟨v,w,hv,hmin,hw,hw'⟩
    have huv : u x = v := (choose_spec (exists_measurable_ratIntervalMin j)).2.2 (g x) v hmin
    subst v
    have hmw : w = m x := Subtype.ext hw
    subst w
    exact ⟨⟨hv,hmin⟩,hw'⟩
  · rintro ⟨⟨hv,hmin⟩,hw'⟩
    exact ⟨u x,m x,hv,hmin,rfl,hw'⟩

def full (f : C(I, ℝ)) (s : Marks) : SignedPath :=
  (⇑f, cellSignRelation f s 0 1 zero_lt_one 0)

theorem meas_full {f : X → C(I, ℝ)} {s : X → Marks} (hf : Measurable f)
    (hs : Measurable s) : Measurable fun x => full (f x) (s x) :=
  (measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable.comp hf).prodMk
    (meas_signed hf hs measurable_const measurable_const (fun _ => zero_lt_one) 0).snd

def state (f : C(I, ℝ)) (s : Marks) (t : I) (h : ℝ) : SignedPath :=
  if hab : (ends f t h).1 < (ends f t h).2 then
    signed f s _ _ hab h else full f s

def pos (f : C(I, ℝ)) (t : I) (h : ℝ) : ℝ :=
  ((t : ℝ) - cellLo f t h) / (cellHi f t h - cellLo f t h)

theorem meas_pos {f : X → C(I, ℝ)} {t : X → I} (hf : Measurable f)
    (ht : Measurable t) (h : ℝ) : Measurable fun x => pos (f x) (t x) h := by
  have he := meas_ends hf ht h
  exact ((measurable_subtypeVal.comp ht).sub (measurable_subtypeVal.comp he.fst)).div
    ((measurable_subtypeVal.comp he.snd).sub (measurable_subtypeVal.comp he.fst))

theorem meas_state {f : X → C(I, ℝ)} {s : X → Marks} {t : X → I}
    (hf : Measurable f) (hs : Measurable s) (ht : Measurable t) (h : ℝ) :
    Measurable fun x => state (f x) (s x) (t x) h := by
  have he := meas_ends hf ht h
  let S := {x | (ends (f x) (t x) h).1 < (ends (f x) (t x) h).2}
  have hS : MeasurableSet S := measurableSet_lt he.fst he.snd
  exact Measurable.dite (s := S)
    (meas_signed (hf.comp measurable_subtypeVal) (hs.comp measurable_subtypeVal)
      (he.fst.comp measurable_subtypeVal) (he.snd.comp measurable_subtypeVal)
      (fun x : S => x.property) h)
    (meas_full (hf.comp measurable_subtypeVal) (hs.comp measurable_subtypeVal)) hS

def stratum (h : ℝ) (J : Finset (Fin k)) (π : Fin k → Fin k) (B : Set (Past k)) :
    Set (Sample k) :=
  {x | past h x ∈ B ∧ (∀ i : J, live x.1.1 (x.1.2 i) h) ∧
    ∀ i j : J, (x.1.2 j ∈ cellOf x.1.1 (x.1.2 i) h ↔ π i = π j)}

theorem meas_stratum (h : ℝ) (J : Finset (Fin k)) (π : Fin k → Fin k)
    {B : Set (Past k)} (hB : MeasurableSet B) : MeasurableSet (stratum h J π B) := by
  unfold stratum
  simp only [Set.ofPred_and]
  refine (hB.preimage (meas_past h)).inter (MeasurableSet.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      meas_live measurable_fst.fst ((measurable_pi_apply i.val).comp measurable_fst.snd) h
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hm : MeasurableSet {x : Sample k | x.1.2 j ∈ cellOf x.1.1 (x.1.2 i) h} :=
      measurableSet_mem_cellOf.preimage (show Measurable fun x : Sample k =>
        (x.1.1,x.1.2 i,h,x.1.2 j) by fun_prop)
    by_cases he : π i = π j
    · simpa only [he, iff_true] using hm
    · simp only [he, iff_false]
      exact hm.compl

end

end LISPowerLaw.Proofs.Branching

end
