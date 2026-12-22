module

public import LISPowerLaw.Frozen.D111_positiveSplitHeight
public import LISPowerLaw.Frozen.D112_positiveSplitTagPiece
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Proofs.CellMeasurability.PositiveSplitHeight
public import LISPowerLaw.Proofs.CellMeasurability.Trace
public import LISPowerLaw.Proofs.CellMeasurability.TaggedCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability
private theorem measurableSet_mem_parent :
    MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ ⋂ l ∈ Set.Iio z.2.2.1, taggedCell z.1 z.2.1 l} := by
  let ratCondition (q : ℚ) (z : C(I, ℝ) × I × ℝ × I) : Prop :=
    (q : ℝ) < z.2.2.1 → z.2.2.2 ∈ taggedCell z.1 z.2.1 (q : ℝ)
  have hEq : {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ ⋂ l ∈ Set.Iio z.2.2.1, taggedCell z.1 z.2.1 l} =
      ⋂ q : ℚ, {z | ratCondition q z} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h q hq
      exact h (q : ℝ) hq
    · intro h l hl
      obtain ⟨q, hlq, hqh⟩ := exists_rat_btwn hl
      have hq : ratCondition q z := h q
      have hmem : z.2.2.2 ∈ taggedCell z.1 z.2.1 (q : ℝ) := hq hqh
      have hsub : excursionFragment z.1 (q : ℝ) ⊆ excursionFragment z.1 l := by
        intro x hx
        exact ⟨hx.1, lt_trans hlq hx.2⟩
      change z.2.2.2 ∈ connectedComponentIn (excursionFragment z.1 l) z.2.1
      exact connectedComponentIn_mono z.2.1 hsub hmem
  rw [hEq]
  refine MeasurableSet.iInter fun q => ?_
  have hh : MeasurableSet {z : C(I, ℝ) × I × ℝ × I | (q : ℝ) < z.2.2.1} := by
    exact measurableSet_lt measurable_const
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hm : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.1 (q : ℝ)} := by
    exact measurableSet_mem_taggedCell.preimage
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have heq : {z : C(I, ℝ) × I × ℝ × I | ratCondition q z} = {z | ¬ (q : ℝ) < z.2.2.1} ∪ {z | z.2.2.2 ∈ taggedCell z.1 z.2.1 (q : ℝ)} := by
    ext z
    change ((q : ℝ) < z.2.2.1 → z.2.2.2 ∈ taggedCell z.1 z.2.1 (q : ℝ)) ↔
      (¬ (q : ℝ) < z.2.2.1 ∨ z.2.2.2 ∈ taggedCell z.1 z.2.1 (q : ℝ))
    tauto
  rw [heq]
  exact hh.compl.union hm

private theorem tagPiece_finite_iff (δ : Set.Ioi (0 : ℝ))
    (f : C(I, ℝ)) (s : ℕ → Sign) (t v : I) :
    v ∈ positiveSplitTagPiece f s t δ ↔
      positiveSplitHeight f s t δ ≠ ⊤ ∧ positiveSplitHeight f s t δ ≠ ⊥ ∧
        v ∈ taggedCell f t (positiveSplitHeight f s t δ).toReal := by
  classical
  let H := positiveSplitHeight f s t δ
  constructor
  · intro hv
    rcases Set.mem_iUnion.mp hv with ⟨h, hv⟩
    rcases Set.mem_iUnion.mp hv with ⟨hh, hv⟩
    change (h : EReal) = H at hh
    have htop : H ≠ ⊤ := by
      intro heq
      rw [heq] at hh
      exact (EReal.coe_ne_top h) hh
    have hbot : H ≠ ⊥ := by
      intro heq
      rw [heq] at hh
      exact (EReal.coe_ne_bot h) hh
    have hr : h = H.toReal := by
      have h' := congrArg EReal.toReal hh
      simpa [H] using h'
    exact ⟨htop, hbot, by simpa [H, hr] using hv⟩
  · rintro ⟨htop, hbot, hv⟩
    have hco : ((H.toReal : ℝ) : EReal) = H := EReal.coe_toReal htop hbot
    refine Set.mem_iUnion.mpr ⟨H.toReal, Set.mem_iUnion.mpr ⟨hco, ?_⟩⟩
    simpa [H] using hv

private theorem siblingPiece_finite_iff (δ : Set.Ioi (0 : ℝ))
    (f : C(I, ℝ)) (s : ℕ → Sign) (t v : I) :
    v ∈ positiveSplitSiblingPiece f s t δ ↔
      positiveSplitHeight f s t δ ≠ ⊤ ∧ positiveSplitHeight f s t δ ≠ ⊥ ∧
        v ∈ (⋂ l ∈ Set.Iio (positiveSplitHeight f s t δ).toReal, taggedCell f t l) ∧
        v ∈ excursionFragment f (positiveSplitHeight f s t δ).toReal ∧
        v ∉ taggedCell f t (positiveSplitHeight f s t δ).toReal := by
  classical
  let H := positiveSplitHeight f s t δ
  constructor
  · intro hv
    rcases Set.mem_iUnion.mp hv with ⟨h, hv⟩
    rcases Set.mem_iUnion.mp hv with ⟨hh, hv⟩
    simp only [Set.mem_sdiff, Set.mem_inter_iff] at hv
    change (h : EReal) = H at hh
    have htop : H ≠ ⊤ := by
      intro heq
      rw [heq] at hh
      exact (EReal.coe_ne_top h) hh
    have hbot : H ≠ ⊥ := by
      intro heq
      rw [heq] at hh
      exact (EReal.coe_ne_bot h) hh
    have hr : h = H.toReal := by
      have h' := congrArg EReal.toReal hh
      simpa [H] using h'
    exact ⟨htop, hbot, by simpa [H, hr] using hv.1.1,
      by simpa [H, hr] using hv.1.2, by simpa [H, hr] using hv.2⟩
  · rintro ⟨htop, hbot, hp, hexc, hnot⟩
    have hco : ((H.toReal : ℝ) : EReal) = H := EReal.coe_toReal htop hbot
    refine Set.mem_iUnion.mpr ⟨H.toReal, Set.mem_iUnion.mpr ⟨hco, ?_⟩⟩
    exact ⟨⟨hp, hexc⟩, hnot⟩

attribute [local irreducible] LISPowerLaw.positiveSplitHeight
  LISPowerLaw.positiveSplitTagPiece LISPowerLaw.positiveSplitSiblingPiece

theorem positiveSplit_measurable :
    ∀ δ : Set.Ioi (0 : ℝ),
      (∃ g : (I → ℝ) × (ℕ → Sign) × I → EReal, Measurable g ∧
        ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t : I),
          g ((f : I → ℝ), w, t) = positiveSplitHeight f w t δ) ∧
      (∃ A : Set ((I → ℝ) × (ℕ → Sign) × I × I), MeasurableSet A ∧
        ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t v : I),
          (((f : I → ℝ), w, t, v) ∈ A ↔ v ∈ positiveSplitTagPiece f w t δ)) ∧
      (∃ A : Set ((I → ℝ) × (ℕ → Sign) × I × I), MeasurableSet A ∧
        ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t v : I),
          (((f : I → ℝ), w, t, v) ∈ A ↔ v ∈ positiveSplitSiblingPiece f w t δ)) := by
  intro δ
  have hheight : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      positiveSplitHeight z.1 z.2.1 z.2.2 δ := measurable_positiveSplitHeight δ
  obtain ⟨g, hg, hgeq⟩ := exists_measurable_extension
    (X := (ℕ → Sign) × I) hheight
  have hTag : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
      z.2.2.2 ∈ positiveSplitTagPiece z.1 z.2.1 z.2.2.1 δ} := by
    let H : C(I, ℝ) × (ℕ → Sign) × I × I → EReal :=
      fun z => positiveSplitHeight z.1 z.2.1 z.2.2.1 δ
    have harg : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I × I =>
        (z.1, z.2.1, z.2.2.1) := by
      exact measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hH : Measurable H := hheight.comp harg
    have hfinite : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        H z ≠ ⊤ ∧ H z ≠ ⊥} := by
      exact (measurableSet_singleton ⊤).preimage hH |>.compl |>.inter
        ((measurableSet_singleton ⊥).preimage hH |>.compl)
    let Y : C(I, ℝ) × (ℕ → Sign) × I × I → C(I, ℝ) × I × ℝ × I :=
      fun z => (z.1, z.2.2.1, H z |>.toReal, z.2.2.2)
    have hY : Measurable Y := by
      exact measurable_fst.prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_ereal_toReal.comp hH).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hcell : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        z.2.2.2 ∈ taggedCell z.1 z.2.2.1 (H z).toReal} :=
      measurableSet_mem_taggedCell.preimage hY
    have heq : {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        z.2.2.2 ∈ positiveSplitTagPiece z.1 z.2.1 z.2.2.1 δ} =
        {z | H z ≠ ⊤ ∧ H z ≠ ⊥} ∩
          {z | z.2.2.2 ∈ taggedCell z.1 z.2.2.1 (H z).toReal} := by
      ext z
      simpa [H, and_assoc] using tagPiece_finite_iff δ z.1 z.2.1 z.2.2.1 z.2.2.2
    rw [heq]
    exact hfinite.inter hcell
  obtain ⟨Atag, hAtag, htagTrace⟩ :=
    exists_trace_of_measurableSet (X := (ℕ → Sign) × (I × I)) hTag
  have hSibling : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
      z.2.2.2 ∈ positiveSplitSiblingPiece z.1 z.2.1 z.2.2.1 δ} := by
    let H : C(I, ℝ) × (ℕ → Sign) × I × I → EReal :=
      fun z => positiveSplitHeight z.1 z.2.1 z.2.2.1 δ
    have harg : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I × I =>
        (z.1, z.2.1, z.2.2.1) := by
      exact measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hH : Measurable H := hheight.comp harg
    have hfinite : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        H z ≠ ⊤ ∧ H z ≠ ⊥} := by
      exact (measurableSet_singleton ⊤).preimage hH |>.compl |>.inter
        ((measurableSet_singleton ⊥).preimage hH |>.compl)
    let Y : C(I, ℝ) × (ℕ → Sign) × I × I → C(I, ℝ) × I × ℝ × I :=
      fun z => (z.1, z.2.2.1, H z |>.toReal, z.2.2.2)
    have hY : Measurable Y := by
      exact measurable_fst.prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_ereal_toReal.comp hH).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hparent : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        z.2.2.2 ∈ ⋂ l ∈ Set.Iio (H z).toReal, taggedCell z.1 z.2.2.1 l} :=
      measurableSet_mem_parent.preimage hY
    have hexc : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        z.2.2.2 ∈ excursionFragment z.1 (H z).toReal} := by
      have htime : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I × I => z.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have hval : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I × I => z.1 z.2.2.2 :=
        continuous_eval.measurable.comp (measurable_fst.prodMk htime)
      have hheight' : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I × I => (H z).toReal :=
        measurable_ereal_toReal.comp hH
      have hIoo : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
          z.2.2.2 ∈ Set.Ioo (0 : I) 1} := measurableSet_Ioo.preimage htime
      exact hIoo.inter (measurableSet_lt hheight' hval)
    have hcell : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        z.2.2.2 ∈ taggedCell z.1 z.2.2.1 (H z).toReal} :=
      measurableSet_mem_taggedCell.preimage hY
    have heq : {z : C(I, ℝ) × (ℕ → Sign) × I × I |
        z.2.2.2 ∈ positiveSplitSiblingPiece z.1 z.2.1 z.2.2.1 δ} =
        {z | H z ≠ ⊤ ∧ H z ≠ ⊥} ∩ {z | z.2.2.2 ∈ ⋂ l ∈ Set.Iio (H z).toReal,
          taggedCell z.1 z.2.2.1 l} ∩ {z | z.2.2.2 ∈ excursionFragment z.1 (H z).toReal} ∩
          {z | z.2.2.2 ∉ taggedCell z.1 z.2.2.1 (H z).toReal} := by
      ext z
      refine (siblingPiece_finite_iff δ z.1 z.2.1 z.2.2.1 z.2.2.2).trans ?_
      constructor
      · rintro ⟨htop, hbot, hp, hexc, hnot⟩
        exact ⟨⟨⟨⟨htop, hbot⟩, hp⟩, hexc⟩, hnot⟩
      · rintro ⟨⟨⟨⟨htop, hbot⟩, hp⟩, hexc⟩, hnot⟩
        exact ⟨htop, hbot, hp, hexc, hnot⟩
    rw [heq]
    exact ((hfinite.inter hparent).inter hexc).inter hcell.compl
  obtain ⟨Asibling, hAsibling, hsiblingTrace⟩ :=
    exists_trace_of_measurableSet (X := (ℕ → Sign) × (I × I)) hSibling
  refine ⟨⟨g, hg, ?_⟩, ⟨Atag, hAtag, ?_⟩, ⟨Asibling, hAsibling, ?_⟩⟩
  · intro f w t
    exact hgeq f (w, t)
  · intro f w t v
    exact htagTrace f (w, (t, v))
  · intro f w t v
    exact hsiblingTrace f (w, (t, v))

end LISPowerLaw.Proofs.CellMeasurability

end

