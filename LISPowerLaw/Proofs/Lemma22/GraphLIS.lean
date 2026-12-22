module

public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Proofs.Setup.W3Perm.Main
public import LISPowerLaw.Proofs.Setup.JointMinBetween
public import LISPowerLaw.Proofs.Setup.JointGraphon
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton
public import LISPowerLaw.Proofs.Regularity.Core

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace LISPowerLaw.Proofs.Lemma22

open LISPowerLaw

/-- Independence transfers an almost-everywhere property from the product law to the paired
random variables. -/
theorem ae_pair_of_indep_of_ae_product {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → X) (V : Ω → Y) (hF : AEMeasurable F P) (hV : AEMeasurable V P)
    (hInd : IndepFun F V P) (A : X → Y → Prop)
    (hA : MeasurableSet {q : X × Y | A q.1 q.2})
    (hprod : ∀ᵐ x ∂(P.map F), ∀ᵐ y ∂(P.map V), A x y) :
    ∀ᵐ ω ∂P, A (F ω) (V ω) := by
  have hmap : P.map (fun ω => (F ω, V ω)) = (P.map F).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hF hV).1 hInd
  have hprod' : ∀ᵐ q : X × Y ∂(P.map F).prod (P.map V), A q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae hA).2 hprod
  let pair : Ω → X × Y := fun ω => (F ω, V ω)
  have hp : HasLaw pair (P.map pair) P := hasLaw_map (hF.prodMk hV)
  have hAmeas : Measurable fun q : X × Y => A q.1 q.2 := measurableSet_setOfPred.1 hA
  change ∀ᵐ ω ∂P, (fun q : X × Y => A q.1 q.2) (pair ω)
  rw [hp.ae_iff hAmeas, hp.map_eq, hmap]
  exact hprod'

/-- When a tuple has no ties, the inverse of its sorting permutation records the strict order of
its values. -/
theorem tuple_sort_symm_lt_iff_of_injective {n : ℕ} {f : Fin n → I}
    (hf : Function.Injective f) (i j : Fin n) :
    (Tuple.sort f).symm i < (Tuple.sort f).symm j ↔ f i < f j := by
  constructor
  · intro hij
    have hle : f i ≤ f j := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (Tuple.monotone_sort f) hij.le
    have hne : f i ≠ f j := by
      intro heq
      apply (ne_of_lt hij)
      exact congrArg (Tuple.sort f).symm (hf heq)
    exact lt_of_le_of_ne hle hne
  · intro hij
    have hne : (Tuple.sort f).symm i ≠ (Tuple.sort f).symm j := by
      intro heq
      have heq' : i = j := by simpa using congrArg (Tuple.sort f) heq
      exact (ne_of_lt hij) (congrArg f heq')
    rcases lt_trichotomy ((Tuple.sort f).symm i) ((Tuple.sort f).symm j) with hlt | heq | hgt
    · exact hlt
    · exact (hne heq).elim
    · have hle : f j ≤ f i := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          (Tuple.monotone_sort f) hgt.le
      exact (not_le_of_gt hij hle).elim

/-- Sorting an injective tuple produces a strictly increasing tuple. -/
theorem strictMono_tuple_sort_of_injective {n : ℕ} {f : Fin n → I}
    (hf : Function.Injective f) : StrictMono fun i : Fin n => f (Tuple.sort f i) := by
  intro i j hij
  have hle : f (Tuple.sort f i) ≤ f (Tuple.sort f j) := Tuple.monotone_sort f hij.le
  have hne : f (Tuple.sort f i) ≠ f (Tuple.sort f j) := by
    intro heq
    apply (ne_of_lt hij)
    exact (Tuple.sort f).injective (hf heq)
  exact lt_of_le_of_ne hle hne

/-- With distinct second coordinates, the induced permutation compares the second coordinates of
the points in the order given by the first-coordinate sorting permutation. -/
theorem inducedPerm_lt_iff_of_injective_snd {n : ℕ} (z : Fin n → I × I)
    (hy : Function.Injective fun i => (z i).2) (i j : Fin n) :
    inducedPerm z i < inducedPerm z j ↔
      (z ((Tuple.sort (fun k : Fin n => (z k).1)) i)).2 <
        (z ((Tuple.sort (fun k : Fin n => (z k).1)) j)).2 := by
  let sx : Equiv.Perm (Fin n) := Tuple.sort (fun k => (z k).1)
  let sy : Equiv.Perm (Fin n) := Tuple.sort (fun k => (z k).2)
  change sy.symm (sx i) < sy.symm (sx j) ↔ (z (sx i)).2 < (z (sx j)).2
  exact tuple_sort_symm_lt_iff_of_injective hy _ _

/-- For an almost-everywhere strict total order, its rank coordinate represents that order on
almost every pair. -/
theorem ae_goodRel_iff_lv_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {rel W : X → X → Prop}
    (h : LISPowerLaw.Setup.W3Perm.GoodRel μ rel W) :
    ∀ᵐ q : X × X ∂μ.prod μ,
      (rel q.1 q.2 ↔
        LISPowerLaw.Setup.W3Perm.lv μ rel q.1 < LISPowerLaw.Setup.W3Perm.lv μ rel q.2) := by
  have hlt : MeasurableSet {q : X × X |
      LISPowerLaw.Setup.W3Perm.lv μ rel q.2 < LISPowerLaw.Setup.W3Perm.lv μ rel q.1} :=
    measurableSet_lt (h.measurable_lv.comp measurable_snd) (h.measurable_lv.comp measurable_fst)
  have hiff : MeasurableSet {q : X × X |
      (rel q.2 q.1 ↔
        LISPowerLaw.Setup.W3Perm.lv μ rel q.2 < LISPowerLaw.Setup.W3Perm.lv μ rel q.1)} := by
    have hrel : MeasurableSet {q : X × X | rel q.2 q.1} := measurable_swap h.meas
    have hset : {q : X × X |
        (rel q.2 q.1 ↔
          LISPowerLaw.Setup.W3Perm.lv μ rel q.2 < LISPowerLaw.Setup.W3Perm.lv μ rel q.1)} =
        {q | rel q.2 q.1} ∩ {q | LISPowerLaw.Setup.W3Perm.lv μ rel q.2 <
          LISPowerLaw.Setup.W3Perm.lv μ rel q.1} ∪
        {q | ¬ rel q.2 q.1} ∩ {q | ¬ (LISPowerLaw.Setup.W3Perm.lv μ rel q.2 <
          LISPowerLaw.Setup.W3Perm.lv μ rel q.1)} := by
      ext q
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hset]
    exact (hrel.inter hlt).union (hrel.compl.inter hlt.compl)
  have hrev : ∀ᵐ q : X × X ∂μ.prod μ,
      (rel q.2 q.1 ↔
        LISPowerLaw.Setup.W3Perm.lv μ rel q.2 < LISPowerLaw.Setup.W3Perm.lv μ rel q.1) := by
    rw [Measure.ae_prod_iff_ae_ae hiff]
    filter_upwards [h.mono_swap, h.ae, h.mono_step] with t h1 h2 h3
    have h4 := measure_eq_zero_iff_ae_notMem.1 (h.atomless
      (LISPowerLaw.Setup.W3Perm.lv μ rel t))
    filter_upwards [h1, h2, h3, h4] with x a1 a2 a3 a4
    constructor
    · intro hxt
      exact lt_of_le_of_ne (a1 hxt) (fun heq => a4 heq)
    · intro hlt'
      by_contra hnot
      have htx : rel t x := by
        by_contra htx
        exact hnot ((h.anti x t (h.symm _ _ a2)).2 htx)
      have hle := le_trans le_self_add (a3 htx)
      exact (not_lt_of_ge hle) hlt'
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hrev
  filter_upwards [hswap] with q hq
  simpa using hq

/-- The a.e. unique-minimum property makes `ExcPrec` an almost-everywhere strict total order. -/
theorem goodRel_excPrec_of_ae_minimum (f : C(I, ℝ)) (s : ℕ → Sign)
    (hmin : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧
        ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u) :
    LISPowerLaw.Setup.W3Perm.GoodRel (volume : Measure I) (ExcPrec f s)
      (LISPowerLaw.Setup.W3Perm.Wf f) := by
  exact
    { meas := measurableSet_excPrec f s
      ae := LISPowerLaw.Setup.W3Perm.ae_wf f hmin
      symm := fun _ _ h => LISPowerLaw.Setup.W3Perm.Wf.symm h
      anti := fun _ _ h => LISPowerLaw.Setup.W3Perm.Wf.anti h
      trans := fun _ _ _ h1 h2 h3 e1 e2 =>
        LISPowerLaw.Setup.W3Perm.Wf.trans_aux h1 h2 h3 e1 e2 }

/-- A unique strict interior minimum between ordered points receives exactly one of the two
signs, so its existence is equivalent to the corresponding disjunction of `MinBetween` facts. -/
theorem exists_uniqueMin_iff_minBetween_or (f : C(I, ℝ)) (s : ℕ → Sign) {x y : I}
    :
    (∃ m : I, x < m ∧ m < y ∧
      ∀ u : I, x ≤ u → u ≤ y → u ≠ m → f m < f u) ↔
      MinBetween f s x y Sign.plus ∨ MinBetween f s x y Sign.minus := by
  constructor
  · rintro ⟨m, hxm, hmy, hstrict⟩
    have hm : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑f) x y m := ⟨hxm, hmy, hstrict⟩
    obtain ⟨sg, hsg⟩ := LISPowerLaw.Setup.W3Perm.exists_minSign (⇑f) s hm
    cases sg with
    | plus => exact Or.inl ((LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).2 hsg)
    | minus => exact Or.inr ((LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).2 hsg)
  · rintro (⟨_, m, hxm, hmy, hstrict, _⟩ | ⟨_, m, hxm, hmy, hstrict, _⟩)
    · exact ⟨m, hxm, hmy, hstrict⟩
    · exact ⟨m, hxm, hmy, hstrict⟩

/-- The R4 path property, expressed as the a.e. existence of a unique strict interior minimum
between ordered times. -/
def HasR4Minimum (f : C(I, ℝ)) : Prop :=
  ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
    ∃ m : I, q.1 < m ∧ m < q.2 ∧
      ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u

/-- The regular-point and distinct-local-minimum path properties from Lemma 2.1 imply the R4
unique-minimum input used by the sampled graph argument. -/
theorem ae_hasR4Minimum_of_ae_path_properties {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : Ω → C(I, ℝ)}
    (hreg : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0)
    (hprops : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima (e ω)) :
    ∀ᵐ ω ∂P, HasR4Minimum (e ω) := by
  simpa only [HasR4Minimum] using
    LISPowerLaw.Proofs.Regularity.ae_uniqueMin_of_ae_path_properties hreg hprops

/-- The path event in R4 is measurable as a function of the continuous path. -/
theorem measurableSet_hasR4Minimum :
    MeasurableSet {f : C(I, ℝ) | HasR4Minimum f} := by
  let s₀ : ℕ → Sign := fun _ => Sign.plus
  have hplus := (LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.plus).preimage
    (show Measurable fun q : C(I, ℝ) × (I × I) => ((q.1, s₀), q.2) by fun_prop)
  have hminus := (LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.minus).preimage
    (show Measurable fun q : C(I, ℝ) × (I × I) => ((q.1, s₀), q.2) by fun_prop)
  have hsign : MeasurableSet {q : C(I, ℝ) × (I × I) |
      MinBetween (⇑q.1) s₀ q.2.1 q.2.2 Sign.plus ∨
      MinBetween (⇑q.1) s₀ q.2.1 q.2.2 Sign.minus} := hplus.union hminus
  have hbad : MeasurableSet {q : C(I, ℝ) × (I × I) |
      q.2.1 < q.2.2 ∧
        ¬ (MinBetween (⇑q.1) s₀ q.2.1 q.2.2 Sign.plus ∨
          MinBetween (⇑q.1) s₀ q.2.1 q.2.2 Sign.minus)} := by
    exact (isOpen_lt (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))).measurableSet.inter
        hsign.compl
  let badVol : C(I, ℝ) → ℝ≥0∞ := fun f =>
    ((volume : Measure (I × I)) ({q : I × I | q.1 < q.2 ∧
      ¬ (MinBetween (⇑f) s₀ q.1 q.2 Sign.plus ∨
        MinBetween (⇑f) s₀ q.1 q.2 Sign.minus)}))
  have hbadVol : Measurable badVol := by
    change Measurable (fun f : C(I, ℝ) =>
      volume (Prod.mk f ⁻¹' {q : C(I, ℝ) × (I × I) |
        q.2.1 < q.2.2 ∧
          ¬ (MinBetween (⇑q.1) s₀ q.2.1 q.2.2 Sign.plus ∨
            MinBetween (⇑q.1) s₀ q.2.1 q.2.2 Sign.minus)}))
    exact measurable_measure_prodMk_left hbad
  have hEq (f : C(I, ℝ)) : HasR4Minimum f ↔ badVol f = 0 := by
    rw [HasR4Minimum, ae_iff]
    have hset : {q : I × I | ¬ (q.1 < q.2 →
        ∃ m : I, q.1 < m ∧ m < q.2 ∧
          ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u)} =
        {q : I × I | q.1 < q.2 ∧
          ¬ (MinBetween f s₀ q.1 q.2 Sign.plus ∨ MinBetween f s₀ q.1 q.2 Sign.minus)} := by
      ext q
      by_cases hxy : q.1 < q.2
      · have hequiv := exists_uniqueMin_iff_minBetween_or
          (f := f) (s := s₀) (x := q.1) (y := q.2)
        simpa [hxy] using not_congr hequiv
      · simp [hxy]
    rw [hset]
  have hset : {f : C(I, ℝ) | HasR4Minimum f} = badVol ⁻¹' {0} := by
    ext f
    exact hEq f
  rw [hset]
  exact measurableSet_preimage hbadVol (measurableSet_singleton 0)

/-- For a.e. pair of times, `ExcPrec` agrees with strict comparison of the `excPsi` coordinates,
assuming the a.e. unique-minimum input. -/
theorem ae_excPrec_iff_excPsi_lt (f : C(I, ℝ)) (s : ℕ → Sign)
    (hmin : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧
        ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u) :
    ∀ᵐ q : I × I ∂(volume : Measure (I × I)),
      (ExcPrec f s q.1 q.2 ↔ excPsi f s q.1 < excPsi f s q.2) := by
  have h := ae_goodRel_iff_lv_lt (goodRel_excPrec_of_ae_minimum f s hmin)
  filter_upwards [h] with q hq
  simpa [excPsi, LISPowerLaw.Setup.W3Perm.lv] using hq
/-- If the excursion/sign state is independent of a uniform sample pair, the fixed-state order
identity lifts to that pair as soon as the unique-minimum property holds for almost every state. -/
theorem ae_excPrec_iff_excPsi_lt_indep_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → C(I, ℝ) × (ℕ → Sign)) (V : Ω → I × I)
    (hX : AEMeasurable X P) (hV : AEMeasurable V P)
    (hVlaw : HasLaw V (volume.prod volume) P) (hInd : IndepFun X V P)
    (hmin : ∀ᵐ a ∂(P.map X), ∀ᵐ q : I × I ∂(volume : Measure (I × I)),
      q.1 < q.2 → ∃ m : I, q.1 < m ∧ m < q.2 ∧
        ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → a.1 m < a.1 u) :
    ∀ᵐ ω ∂P,
      (ExcPrec (⇑(X ω).1) (X ω).2 (V ω).1 (V ω).2 ↔
        excPsi (⇑(X ω).1) (X ω).2 (V ω).1 < excPsi (⇑(X ω).1) (X ω).2 (V ω).2) := by
  let A : C(I, ℝ) × (ℕ → Sign) → (I × I) → Prop := fun a q =>
    (ExcPrec (⇑a.1) a.2 q.1 q.2 ↔ excPsi (⇑a.1) a.2 q.1 < excPsi (⇑a.1) a.2 q.2)
  have hminOrder : ∀ᵐ a ∂(P.map X), ∀ᵐ q : I × I ∂(volume : Measure (I × I)), A a q := by
    filter_upwards [hmin] with a ha
    exact ae_excPrec_iff_excPsi_lt a.1 a.2 ha
  have hset : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | A q.1 q.2} := by
    have hplus := LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.plus
    have hminus := LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.minus
    have hminusSwap := hminus.preimage
      (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => (q.1, q.2.swap) by fun_prop)
    have hrel : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
        ExcPrec (⇑q.1.1) q.1.2 q.2.1 q.2.2} := by
      change MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
        MinBetween (⇑q.1.1) q.1.2 q.2.1 q.2.2 Sign.plus ∨
          MinBetween (⇑q.1.1) q.1.2 q.2.2 q.2.1 Sign.minus}
      exact hplus.union hminusSwap
    have hψ1 : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) =>
        excPsi (⇑q.1.1) q.1.2 q.2.1 := by
      exact LISPowerLaw.Setup.measurable_excPsi_joint.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hψ2 : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) =>
        excPsi (⇑q.1.1) q.1.2 q.2.2 := by
      exact LISPowerLaw.Setup.measurable_excPsi_joint.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hlt : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
        excPsi (⇑q.1.1) q.1.2 q.2.1 < excPsi (⇑q.1.1) q.1.2 q.2.2} :=
      measurableSet_lt hψ1 hψ2
    have hrepr : {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | A q.1 q.2} =
        {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
          ExcPrec (⇑q.1.1) q.1.2 q.2.1 q.2.2} ∩
          {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
            excPsi (⇑q.1.1) q.1.2 q.2.1 < excPsi (⇑q.1.1) q.1.2 q.2.2} ∪
        {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
          ¬ ExcPrec (⇑q.1.1) q.1.2 q.2.1 q.2.2} ∩
          {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
            ¬ excPsi (⇑q.1.1) q.1.2 q.2.1 < excPsi (⇑q.1.1) q.1.2 q.2.2} := by
      ext q
      simp only [A, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases he : ExcPrec (⇑q.1.1) q.1.2 q.2.1 q.2.2 <;>
        by_cases hp : excPsi (⇑q.1.1) q.1.2 q.2.1 < excPsi (⇑q.1.1) q.1.2 q.2.2 <;>
          simp [he, hp]
    rw [hrepr]
    exact (hrel.inter hlt).union (hrel.compl.inter hlt.compl)
  have hprod : ∀ᵐ a ∂(P.map X), ∀ᵐ q ∂(P.map V), A a q := by
    filter_upwards [hminOrder] with a ha
    simpa only [hVlaw.map_eq, ← Measure.volume_eq_prod] using ha
  exact ae_pair_of_indep_of_ae_product X V hX hV hInd A hset hprod
/-- With R4 and independence of the excursion/sign state from the iid sample, each sampled pair
has the almost-sure excursion-order/height-order equivalence. -/
theorem ae_excPrec_iff_excPsi_lt_random_iid_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P)
    (hR4 : ∀ᵐ ω ∂P, HasR4Minimum (e ω)) {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂P,
      (ExcPrec (e ω) (s ω) (U i ω) (U j ω) ↔
        excPsi (e ω) (s ω) (U i ω) < excPsi (e ω) (s ω) (U j ω)) := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let V : Ω → I × I := fun ω => (U i ω, U j ω)
  have hX : AEMeasurable X P := he.aemeasurable.prodMk hs
  have hV : AEMeasurable V P := by
    exact (hU.aemeasurable.eval i).prodMk (hU.aemeasurable.eval j)
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hpairLaw : HasLaw (fun v : ℕ → I => (v i, v j)) (volume.prod volume) Pi := by
    refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => (volume : Measure I)) hij
  have hVlaw : HasLaw V (volume.prod volume) P := by
    convert hpairLaw.comp hU using 1
    rfl
  have hInd : IndepFun X V P := by
    exact hU_ind.comp measurable_id
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hR4map : ∀ᵐ a ∂(P.map X),
      ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
        ∃ m : I, q.1 < m ∧ m < q.2 ∧
          ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → a.1 m < a.1 u := by
    have hpred : MeasurableSet {a : C(I, ℝ) × (ℕ → Sign) |
        HasR4Minimum a.1} :=
      measurableSet_hasR4Minimum.preimage measurable_fst
    have hXlaw : HasLaw X (P.map X) P := hasLaw_map hX
    have hR4State : ∀ᵐ a ∂(P.map X), HasR4Minimum a.1 := by
      rw [← hXlaw.ae_iff (measurableSet_setOfPred.1 hpred)]
      exact hR4
    simpa [HasR4Minimum] using hR4State
  exact ae_excPrec_iff_excPsi_lt_indep_pair X V hX hV hVlaw hInd hR4map
    |>.mono fun ω hω => by simpa [X, V] using hω

/-- R4 supplies the strict minimizing point between each fixed pair of distinct sampled times,
almost surely, after averaging over both the independent state and sample. -/
theorem ae_uniqueMin_iid_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P)
    (hR4 : ∀ᵐ ω ∂P, HasR4Minimum (e ω)) {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, U i ω < U j ω →
      ∃ m : I, U i ω < m ∧ m < U j ω ∧
        ∀ v : I, U i ω ≤ v → v ≤ U j ω → v ≠ m → e ω m < e ω v := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let V : Ω → I × I := fun ω => (U i ω, U j ω)
  have hX : AEMeasurable X P := he.aemeasurable.prodMk hs
  have hV : AEMeasurable V P := by
    exact (hU.aemeasurable.eval i).prodMk (hU.aemeasurable.eval j)
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hpairLaw : HasLaw (fun v : ℕ → I => (v i, v j)) (volume.prod volume) Pi := by
    refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => (volume : Measure I)) hij
  have hVlaw : HasLaw V (volume.prod volume) P := by
    convert hpairLaw.comp hU using 1
    rfl
  have hInd : IndepFun X V P := by
    exact hU_ind.comp measurable_id
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hR4map : ∀ᵐ a ∂(P.map X),
      ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
        ∃ m : I, q.1 < m ∧ m < q.2 ∧
          ∀ v : I, q.1 ≤ v → v ≤ q.2 → v ≠ m → a.1 m < a.1 v := by
    have hpred : MeasurableSet {a : C(I, ℝ) × (ℕ → Sign) |
        HasR4Minimum a.1} :=
      measurableSet_hasR4Minimum.preimage measurable_fst
    have hXlaw : HasLaw X (P.map X) P := hasLaw_map hX
    have hR4State : ∀ᵐ a ∂(P.map X), HasR4Minimum a.1 := by
      rw [← hXlaw.ae_iff (measurableSet_setOfPred.1 hpred)]
      exact hR4
    simpa [HasR4Minimum] using hR4State
  let A : C(I, ℝ) × (ℕ → Sign) → (I × I) → Prop := fun a q =>
    q.1 < q.2 → ∃ m : I, q.1 < m ∧ m < q.2 ∧
      ∀ v : I, q.1 ≤ v → v ≤ q.2 → v ≠ m → a.1 m < a.1 v
  have hset : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | A q.1 q.2} := by
    let s₀ : ℕ → Sign := fun _ => Sign.plus
    have hplus := (LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.plus).preimage
      (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => ((q.1.1, s₀), q.2) by fun_prop)
    have hminus := (LISPowerLaw.Setup.gate_measurableSet_minBetween_joint Sign.minus).preimage
      (show Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) => ((q.1.1, s₀), q.2) by fun_prop)
    have hsign : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
        MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.plus ∨
          MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.minus} := hplus.union hminus
    have hlt : MeasurableSet {q : I × I | q.1 < q.2} :=
      (isOpen_lt (continuous_subtypeVal.comp continuous_fst)
        (continuous_subtypeVal.comp continuous_snd)).measurableSet
    have hrepr : {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | A q.1 q.2} =
        {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | ¬ q.2.1 < q.2.2} ∪
          ({q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) | q.2.1 < q.2.2} ∩
            {q : (C(I, ℝ) × (ℕ → Sign)) × (I × I) |
              MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.plus ∨
              MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.minus}) := by
      ext q
      by_cases hxy : q.2.1 < q.2.2
      · have hequiv := exists_uniqueMin_iff_minBetween_or
          (f := q.1.1) (s := s₀) (x := q.2.1) (y := q.2.2)
        change (q.2.1 < q.2.2 → ∃ m : I, q.2.1 < m ∧ m < q.2.2 ∧
          ∀ v : I, q.2.1 ≤ v → v ≤ q.2.2 → v ≠ m → q.1.1 m < q.1.1 v) ↔
          (¬ q.2.1 < q.2.2 ∨ (q.2.1 < q.2.2 ∧
            (MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.plus ∨
              MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.minus)))
        simp only [hxy, true_implies, not_true_eq_false, false_or, true_and]
        exact hequiv
      · change (q.2.1 < q.2.2 → ∃ m : I, q.2.1 < m ∧ m < q.2.2 ∧
          ∀ v : I, q.2.1 ≤ v → v ≤ q.2.2 → v ≠ m → q.1.1 m < q.1.1 v) ↔
          (¬ q.2.1 < q.2.2 ∨ (q.2.1 < q.2.2 ∧
            (MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.plus ∨
              MinBetween (⇑q.1.1) s₀ q.2.1 q.2.2 Sign.minus)))
        simp [hxy]
    rw [hrepr]
    exact (hlt.preimage measurable_snd).compl.union ((hlt.preimage measurable_snd).inter hsign)
  have hprod : ∀ᵐ a ∂(P.map X), ∀ᵐ q ∂(P.map V), A a q := by
    filter_upwards [hR4map] with a ha
    simpa only [A, hVlaw.map_eq, ← Measure.volume_eq_prod] using ha
  have hω := ae_pair_of_indep_of_ae_product X V hX hV hInd A hset hprod
  simpa [X, V, A] using hω

/-- Distinct coordinates of an iid uniform sequence are almost surely unequal. -/
theorem ae_iid_coordinates_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    {i j : ℕ} (hij : i ≠ j) : ∀ᵐ ω ∂P, U i ω ≠ U j ω := by
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hpairLaw : HasLaw (fun v : ℕ → I => (v i, v j)) (volume.prod volume) Pi := by
    refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => (volume : Measure I)) hij
  have hne : Measurable fun q : I × I => q.1 ≠ q.2 := by fun_prop
  have hneq : MeasurableSet {q : I × I | q.1 ≠ q.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hae : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 ≠ q.2 := by
    change ∀ᵐ q : I × I ∂(volume : Measure I).prod (volume : Measure I), q.1 ≠ q.2
    apply (Measure.ae_prod_iff_ae_ae hneq).2
    filter_upwards [] with x
    have hx : ∀ᵐ y : I ∂(volume : Measure I), y ≠ x := by
      rw [ae_iff]
      simp
    filter_upwards [hx] with y hy
    exact Ne.symm hy
  have hpair : HasLaw (fun ω => (U i ω, U j ω)) (volume.prod volume) P := by
    convert hpairLaw.comp hU using 1
    rfl
  rw [hpair.ae_iff hne]
  exact hae

/-- The R1 null exceptional set is avoided by each fixed uniform sample coordinate when the
excursion/sign state is independent of the iid sample. -/
theorem ae_sampled_point_regular {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P)
    (hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0)
    (i : ℕ) : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U i ω) := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let T : Ω → I := fun ω => U i ω
  have hX : AEMeasurable X P := he.aemeasurable.prodMk hs
  have hT : AEMeasurable T P := hU.aemeasurable.eval i
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hEvalLaw : HasLaw (fun v : ℕ → I => v i) (volume : Measure I) Pi := by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    simpa [Pi] using
      (Measure.infinitePi_map_eval (μ := fun _ : ℕ => (volume : Measure I)) (i := i))
  have hTlaw : HasLaw T (volume : Measure I) P := by
    convert hEvalLaw.comp hU using 1
    rfl
  have hInd : IndepFun X T P := hU_ind.comp measurable_id (measurable_pi_apply i)
  have hjoint : MeasurableSet {q : C(I, ℝ) × I | IsRegularPoint q.1 q.2} :=
    LISPowerLaw.Setup.measurableSet_isRegularPoint_joint
  have hbad : MeasurableSet {q : C(I, ℝ) × I | ¬ IsRegularPoint q.1 q.2} := hjoint.compl
  have hvol : Measurable (fun f : C(I, ℝ) => volume {t : I | ¬ IsRegularPoint f t}) := by
    have hsec : (fun f : C(I, ℝ) => volume {t : I | ¬ IsRegularPoint f t}) =
        fun f => volume ((fun t : I => (f, t)) ⁻¹'
          {q : C(I, ℝ) × I | ¬ IsRegularPoint q.1 q.2}) := by
      funext f
      rfl
    rw [hsec]
    exact measurable_measure_prodMk_left hbad
  have hR1set : MeasurableSet {f : C(I, ℝ) |
      volume {t : I | ¬ IsRegularPoint f t} = 0} :=
    measurableSet_preimage hvol (measurableSet_singleton 0)
  have hR1state : ∀ᵐ a ∂(P.map X),
      volume {t : I | ¬ IsRegularPoint a.1 t} = 0 := by
    have hXlaw : HasLaw X (P.map X) P := hasLaw_map hX
    have hstateSet : MeasurableSet {a : C(I, ℝ) × (ℕ → Sign) |
        volume {t : I | ¬ IsRegularPoint a.1 t} = 0} := hR1set.preimage measurable_fst
    rw [← hXlaw.ae_iff (measurableSet_setOfPred.1 hstateSet)]
    exact hR1
  let A : C(I, ℝ) × (ℕ → Sign) → I → Prop := fun a t => IsRegularPoint a.1 t
  have hset : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I | A q.1 q.2} := by
    change MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I |
      IsRegularPoint q.1.1 q.2}
    exact hjoint.preimage (show Measurable fun q :
      (C(I, ℝ) × (ℕ → Sign)) × I => (q.1.1, q.2) by fun_prop)
  have hprod : ∀ᵐ a ∂(P.map X), ∀ᵐ t ∂(P.map T), A a t := by
    filter_upwards [hR1state] with a ha
    have hreg : ∀ᵐ t : I ∂(volume : Measure I), IsRegularPoint a.1 t := by
      rw [ae_iff]
      exact ha
    simpa only [hTlaw.map_eq] using hreg
  have hω := ae_pair_of_indep_of_ae_product X T hX hT hInd A hset hprod
  simpa [X, T, A] using hω

/-- Independence from the evaluated continuous path implies independence from its `C(I, ℝ)`
representation, since evaluation generates the Borel sigma algebra on that path space. -/
theorem indepFun_continuousMap_of_coe {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (hInd : IndepFun (fun ω => ((fun t : I => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P) :
    IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P := by
  let pathState : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t : I => e ω t), s ω)
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let mPath : MeasurableSpace ((I → ℝ) × (ℕ → Sign)) := inferInstance
  let mState : MeasurableSpace (C(I, ℝ) × (ℕ → Sign)) := inferInstance
  have heAlt : Measurable[MeasurableSpace.comap pathState mPath, inferInstance] e := by
    apply (@ContinuousMap.measurable_iff_eval I ℝ _ _ _ _ _ _ _ _ Ω
      (mPath.comap pathState) e).2
    intro t
    exact ((measurable_pi_apply t).comp measurable_fst).comp (comap_measurable pathState)
  have hsAlt : Measurable[MeasurableSpace.comap pathState mPath, inferInstance] s := by
    exact measurable_snd.comp (comap_measurable pathState)
  have hXAlt : Measurable[MeasurableSpace.comap pathState mPath, mState] X :=
    heAlt.prodMk hsAlt
  rw [IndepFun_iff] at hInd ⊢
  intro a b ha hb
  rcases ha with ⟨a', ha', haEq⟩
  have haY : MeasurableSet[mPath.comap pathState] a := by
    rw [← haEq]
    exact hXAlt ha'
  exact hInd a b haY hb

/-- On a regular pair with a unique interior minimum, the cographon edge convention is exactly
the plus sign on the minimum between the ordered points. -/
theorem cographonRel_iff_minBetween_plus (f : C(I, ℝ)) (s : ℕ → Sign) {x y : I}
    (hxy : x < y) (hx : IsRegularPoint f x) (hy : IsRegularPoint f y)
    (m : I) (hm : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑f) x y m) :
    cographonRel f s x y ↔ MinBetween f s x y Sign.plus := by
  have hplus_or_minus : MinBetween f s x y Sign.plus ∨ MinBetween f s x y Sign.minus := by
    obtain ⟨sg, hsg⟩ := LISPowerLaw.Setup.W3Perm.exists_minSign (⇑f) s hm
    cases sg with
    | plus => exact Or.inl ((LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).2 hsg)
    | minus => exact Or.inr ((LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).2 hsg)
  have hno_reverse : ¬ MinBetween f s y x Sign.minus := by
    intro hrev
    exact (not_lt_of_ge hrev.1.le) hxy
  have hsign : ¬ MinBetween f s x y Sign.minus ↔ MinBetween f s x y Sign.plus := by
    constructor
    · intro hnot
      rcases hplus_or_minus with hp | hm'
      · exact hp
      · exact (hnot hm').elim
    · intro hp hm'
      have hplus := (LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).1 hp
      have hminus := (LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).1 hm'
      exact absurd (LISPowerLaw.Setup.W3Perm.MinSign.unique hplus hminus) (by decide)
  rw [cographonRel]
  simp only [hx, hy, true_and, hno_reverse, or_false]
  exact hsign

/-- A finite graph whose edges are exactly the increasing pairs of a permutation has clique
number equal to the permutation's longest increasing subsequence. -/
theorem cliqueNum_eq_permLIS_of_adj_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n))
    (hadj : ∀ i j : Fin n, i < j → (G.Adj i j ↔ π i < π j)) :
    G.cliqueNum = permLIS π := by
  classical
  have hclique (S : Finset (Fin n)) :
      G.IsClique (S : Set (Fin n)) ↔
        ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j := by
    constructor
    · intro hS i hi j hj hij
      exact (hadj i j hij).mp (hS hi hj (ne_of_lt hij))
    · intro hS i hi j hj hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact (hadj i j hij).mpr (hS i hi j hj hij)
      · have hji' : G.Adj j i := (hadj j i hji).mpr (hS j hj i hi hji)
        exact hji'.symm
  have hperm_le : permLIS π ≤ G.cliqueNum := by
    unfold permLIS
    apply Finset.sup_le
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hinc⟩
    exact SimpleGraph.IsClique.card_le_cliqueNum ((hclique S).2 hinc)
  have hclique_le : G.cliqueNum ≤ permLIS π := by
    unfold SimpleGraph.cliqueNum
    have hnon : {k | ∃ S, G.IsNClique k S}.Nonempty := ⟨0, ⟨∅, by simp⟩⟩
    refine csSup_le hnon ?_
    intro k hk
    rcases hk with ⟨S, hS⟩
    rw [SimpleGraph.isNClique_iff] at hS
    rw [← hS.2]
    unfold permLIS
    exact Finset.le_sup (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hclique S).1 hS.1⟩)
  exact le_antisymm hclique_le hperm_le
/-- Relabeling the vertices of a finite graph by a permutation preserves its clique number. -/
theorem cliqueNum_eq_cliqueNum_map_perm {n : ℕ} (G : SimpleGraph (Fin n))
    (perm : Equiv.Perm (Fin n)) :
    G.cliqueNum = (G.map perm.toEmbedding).cliqueNum := by
  have hback : ((G.map perm.toEmbedding).map perm.symm.toEmbedding) = G := by
    ext i j
    simp
  have hforward : G.cliqueNum ≤ (G.map perm.toEmbedding).cliqueNum := by
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    have hS' := hS.map (f := perm.toEmbedding)
    rw [← hS.card_eq, ← Finset.card_map]
    exact hS'.isClique.card_le_cliqueNum
  have hbackward : (G.map perm.toEmbedding).cliqueNum ≤ G.cliqueNum := by
    obtain ⟨S, hS⟩ := (G.map perm.toEmbedding).exists_isNClique_cliqueNum
    have hS' := hS.map (f := perm.symm.toEmbedding)
    rw [hback] at hS'
    rw [← hS.card_eq, ← Finset.card_map]
    exact hS'.isClique.card_le_cliqueNum
  exact le_antisymm hforward hbackward

/-- Flip each sign while keeping its indexing by local minima. -/
def flipSign : Sign → Sign
  | .plus => .minus
  | .minus => .plus

/-- The sign process with every sign reversed. -/
def flipSigns (s : ℕ → Sign) : ℕ → Sign := fun i => flipSign (s i)
/-- Flipping the process also exchanges minus and plus `MinBetween` predicates. -/
theorem minBetween_flip_minus_iff (f : I → ℝ) (s : ℕ → Sign) (x y : I) :
    MinBetween f (flipSigns s) x y Sign.minus ↔ MinBetween f s x y Sign.plus := by
  unfold MinBetween
  constructor
  · rintro ⟨hxy, m, hxm, hmy, hstrict, hsg⟩
    refine ⟨hxy, m, hxm, hmy, hstrict, ?_⟩
    rcases hsg with ⟨j, hmin, hleast, hsign⟩
    refine ⟨j, hmin, hleast, ?_⟩
    cases hs : s j <;> simp [flipSigns, flipSign, hs] at hsign ⊢
  · rintro ⟨hxy, m, hxm, hmy, hstrict, hsg⟩
    refine ⟨hxy, m, hxm, hmy, hstrict, ?_⟩
    rcases hsg with ⟨j, hmin, hleast, hsign⟩
    refine ⟨j, hmin, hleast, ?_⟩
    cases hs : s j <;> simp [flipSigns, flipSign, hs] at hsign ⊢

/-- On regular endpoints with a unique interior minimum, flipping all signs complements the
cographon relation. -/
theorem cographonRel_flip_iff_not (f : C(I, ℝ)) (s : ℕ → Sign) {x y : I}
    (hxy : x < y) (hx : IsRegularPoint f x) (hy : IsRegularPoint f y)
    (m : I) (hm : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑f) x y m) :
    cographonRel f (flipSigns s) x y ↔ ¬ cographonRel f s x y := by
  have hrev : ¬ MinBetween f s y x Sign.minus := by
    intro h
    exact (not_lt_of_ge h.1.le) hxy
  have hrevFlip : ¬ MinBetween f (flipSigns s) y x Sign.minus := by
    intro h
    exact (not_lt_of_ge h.1.le) hxy
  have hpm : MinBetween f s x y Sign.plus ∨ MinBetween f s x y Sign.minus := by
    obtain ⟨sg, hsg⟩ := LISPowerLaw.Setup.W3Perm.exists_minSign (⇑f) s hm
    cases sg with
    | plus => exact Or.inl ((LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).2 hsg)
    | minus => exact Or.inr ((LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).2 hsg)
  have hnotPlus : ¬ MinBetween f s x y Sign.plus ↔ MinBetween f s x y Sign.minus := by
    constructor
    · intro hnot
      rcases hpm with hp | hm'
      · exact (hnot hp).elim
      · exact hm'
    · intro hm' hp
      have hp' := (LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).1 hp
      have hm'' := (LISPowerLaw.Setup.W3Perm.minBetween_iff hm _).1 hm'
      exact absurd (LISPowerLaw.Setup.W3Perm.MinSign.unique hp' hm'') (by decide)
  rw [cographonRel, cographonRel]
  simp only [hx, hy, true_and, hrev, hrevFlip, or_false]
  rw [minBetween_flip_minus_iff]
  constructor
  · intro hnp hnn
    exact hnn (hnotPlus.mp hnp)
  · intro hnn hp
    have hm : MinBetween f s x y Sign.minus := by
      by_contra hminus
      exact hnn hminus
    exact (hnotPlus.mpr hm) hp

/-- The cographon relation is symmetric in its time arguments. -/
theorem cographonRel_symm (f : C(I, ℝ)) (s : ℕ → Sign) (x y : I) :
    cographonRel f s x y ↔ cographonRel f s y x := by
  unfold cographonRel
  constructor
  · intro h hbad
    exact h ⟨hbad.2.1, hbad.1, Or.symm hbad.2.2⟩
  · intro h hbad
    exact h ⟨hbad.2.1, hbad.1, Or.symm hbad.2.2⟩

/-- Flipping signs complements the relation for any distinct regular pair with a unique strict
interior minimum between its two times. -/
theorem cographonRel_flip_iff_not_of_pair (f : C(I, ℝ)) (s : ℕ → Sign) {x y : I}
    (hne : x ≠ y) (hx : IsRegularPoint f x) (hy : IsRegularPoint f y)
    (hmin : (x < y → ∃ m : I, x < m ∧ m < y ∧
        ∀ v : I, x ≤ v → v ≤ y → v ≠ m → f m < f v) ∧
      (y < x → ∃ m : I, y < m ∧ m < x ∧
        ∀ v : I, y ≤ v → v ≤ x → v ≠ m → f m < f v)) :
    cographonRel f (flipSigns s) x y ↔ ¬ cographonRel f s x y := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · obtain ⟨m, hxm, hmy, hstrict⟩ := hmin.1 hxy
    have hm : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑f) x y m := ⟨hxm, hmy, hstrict⟩
    exact cographonRel_flip_iff_not f s hxy hx hy m hm
  · obtain ⟨m, hym, hmx, hstrict⟩ := hmin.2 hyx
    have hm : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑f) y x m := ⟨hym, hmx, hstrict⟩
    have h := cographonRel_flip_iff_not f s hyx hy hx m hm
    exact (cographonRel_symm f (flipSigns s) y x).symm.trans
      (h.trans (not_congr (cographonRel_symm f s y x)))

theorem sortedSample_cliqueNum_eq_permLIS {n : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign)
    (u : Fin n → I)
    (hu : Function.Injective u)
    (hreg : ∀ i, IsRegularPoint f (u (Tuple.sort u i)))
    (hmin : ∀ i j, i < j →
      ∃ m : I, u (Tuple.sort u i) < m ∧ m < u (Tuple.sort u j) ∧
        ∀ v : I, u (Tuple.sort u i) ≤ v → v ≤ u (Tuple.sort u j) → v ≠ m → f m < f v)
    (horder : ∀ i j, i < j →
      (ExcPrec f s (u (Tuple.sort u i)) (u (Tuple.sort u j)) ↔
        excPsi f s (u (Tuple.sort u i)) < excPsi f s (u (Tuple.sort u j))))
    (hy : Function.Injective fun i => excPsi f s (u i)) :
    (sampledGraph (cographon f s) fun i => u (Tuple.sort u i)).cliqueNum =
      permLIS (inducedPerm fun i => (u i, excPsi f s (u i))) := by
  let sx : Equiv.Perm (Fin n) := Tuple.sort u
  let z : Fin n → I × I := fun i => (u i, excPsi f s (u i))
  have hsorted : StrictMono fun i : Fin n => u (sx i) :=
    strictMono_tuple_sort_of_injective hu
  have hAdj : ∀ i j : Fin n,
      i < j →
        ((sampledGraph (cographon f s) fun k => u (sx k)).Adj i j ↔
          (inducedPerm z) i < (inducedPerm z) j) := by
    intro i j hij
    have htime := hsorted hij
    obtain ⟨m, hleft, hright, hstrict⟩ := hmin i j hij
    have hminpt : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑f) (u (sx i)) (u (sx j)) m :=
      ⟨hleft, hright, hstrict⟩
    have hedge : cographonRel f s (u (sx i)) (u (sx j)) ↔
        excPsi f s (u (sx i)) < excPsi f s (u (sx j)) := by
      calc
        cographonRel f s (u (sx i)) (u (sx j)) ↔
            MinBetween f s (u (sx i)) (u (sx j)) Sign.plus :=
          cographonRel_iff_minBetween_plus f s htime (hreg i) (hreg j) m hminpt
        _ ↔ ExcPrec f s (u (sx i)) (u (sx j)) :=
          (LISPowerLaw.Setup.W3Perm.excPrec_of_lt htime).symm
        _ ↔ excPsi f s (u (sx i)) < excPsi f s (u (sx j)) := horder i j hij
    have hπ := inducedPerm_lt_iff_of_injective_snd z hy i j
    change (i ≠ j ∧ cographonRel f s (u (sx i)) (u (sx j))) ↔
      (inducedPerm z) i < (inducedPerm z) j
    constructor
    · rintro ⟨_, hedge'⟩
      exact hπ.mpr (hedge.mp hedge')
    · intro hlt
      exact ⟨ne_of_lt hij, hedge.mpr (hπ.mp hlt)⟩
  have hsortedGraph :
      (sampledGraph (cographon f s) fun i => u (sx i)).cliqueNum =
        permLIS (inducedPerm z) :=
    cliqueNum_eq_permLIS_of_adj_iff _ _ hAdj
  simpa [z] using hsortedGraph

/-- Sorting the sample vertices does not change the graph's clique number. Consequently, the
originally labeled sampled graph has the same clique number as the induced permutation's LIS on a
good finite sample. -/
theorem sampledGraph_cliqueNum_eq_permLIS_of_goodSample {n : ℕ}
    (f : C(I, ℝ)) (s : ℕ → Sign) (u : Fin n → I)
    (hu : Function.Injective u)
    (hreg : ∀ i, IsRegularPoint f (u (Tuple.sort u i)))
    (hmin : ∀ i j, i < j →
      ∃ m : I, u (Tuple.sort u i) < m ∧ m < u (Tuple.sort u j) ∧
        ∀ v : I, u (Tuple.sort u i) ≤ v → v ≤ u (Tuple.sort u j) → v ≠ m → f m < f v)
    (horder : ∀ i j, i < j →
      (ExcPrec f s (u (Tuple.sort u i)) (u (Tuple.sort u j)) ↔
        excPsi f s (u (Tuple.sort u i)) < excPsi f s (u (Tuple.sort u j))))
    (hy : Function.Injective fun i => excPsi f s (u i)) :
    (sampledGraph (cographon f s) u).cliqueNum =
      permLIS (inducedPerm fun i => (u i, excPsi f s (u i))) := by
  let sx : Equiv.Perm (Fin n) := Tuple.sort u
  let G := sampledGraph (cographon f s) u
  let H := sampledGraph (cographon f s) fun i => u (sx i)
  have hgraph : H = G.map sx.symm.toEmbedding := by
    ext i j
    rw [SimpleGraph.map_adj]
    change (i ≠ j ∧ cographonRel f s (u (sx i)) (u (sx j))) ↔
      (∃ a b, G.Adj a b ∧ sx.symm a = i ∧ sx.symm b = j)
    constructor
    · rintro ⟨hne, hrel⟩
      refine ⟨sx i, sx j, ?_, by simp, by simp⟩
      exact ⟨fun heq => hne (sx.injective heq), hrel⟩
    · rintro ⟨a, b, hab, ha, hb⟩
      have ha' : a = sx i := by simpa using congrArg sx ha
      have hb' : b = sx j := by simpa using congrArg sx hb
      subst a
      subst b
      change sx i ≠ sx j ∧ cographonRel f s (u (sx i)) (u (sx j)) at hab
      have hne : i ≠ j := fun heq => hab.1 (congrArg sx heq)
      exact ⟨hne, hab.2⟩
  have hnum : G.cliqueNum = H.cliqueNum := by
    calc G.cliqueNum = (G.map sx.symm.toEmbedding).cliqueNum :=
          cliqueNum_eq_cliqueNum_map_perm G sx.symm
      _ = H.cliqueNum := congrArg SimpleGraph.cliqueNum hgraph.symm
  rw [hnum]
  exact sortedSample_cliqueNum_eq_permLIS f s u hu hreg hmin horder hy
/-- Conditional stochastic form of the clique pathwise gate. R1 supplies regularity of every
sampled point, R4 supplies the unique minima, and iid uniforms give distinct time coordinates. -/
theorem ae_clique_pathwise_of_R1_R4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P)
    (hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0)
    (hR4 : ∀ᵐ ω ∂P, HasR4Minimum (e ω)) :
    ∀ n, ∀ᵐ ω ∂P,
      (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum =
        permLIS (inducedPerm fun i : Fin n => (U i ω, excPsi (e ω) (s ω) (U i ω))) := by
  intro n
  have hregAll : ∀ᵐ ω ∂P, ∀ i : ℕ, IsRegularPoint (e ω) (U i ω) := by
    rw [ae_all_iff]
    exact fun i => ae_sampled_point_regular e s U he hs hU hU_ind hR1 i
  have hneAll : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → U i ω ≠ U j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun _ h => (h rfl).elim
    · filter_upwards [ae_iid_coordinates_ne U hU hij] with ω hne
      exact fun _ => hne
  have hminAll : ∀ᵐ ω ∂P, ∀ i j : ℕ, U i ω < U j ω →
      ∃ m : I, U i ω < m ∧ m < U j ω ∧
        ∀ v : I, U i ω ≤ v → v ≤ U j ω → v ≠ m → e ω m < e ω v := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst j
      filter_upwards [] with ω
      intro hlt
      exact (lt_irrefl _ hlt).elim
    · exact ae_uniqueMin_iid_pair e s U he hs hU hU_ind hR4 hij
  have horderAll : ∀ᵐ ω ∂P, ∀ i j : ℕ,
      (ExcPrec (e ω) (s ω) (U i ω) (U j ω) ↔
        excPsi (e ω) (s ω) (U i ω) < excPsi (e ω) (s ω) (U j ω)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun ω => by simp [ExcPrec, MinBetween]
    · exact ae_excPrec_iff_excPsi_lt_random_iid_pair e s U he hs hU hU_ind hR4 hij
  filter_upwards [hregAll, hneAll, hminAll, horderAll] with ω hreg hne hmin horder
  let u : Fin n → I := fun i => U i ω
  have hu : Function.Injective u := by
    intro i j hij
    by_contra hneij
    have hneNat : i.val ≠ j.val := by
      intro h
      apply hneij
      exact Fin.ext h
    exact (hne i.val j.val hneNat) (by simpa [u] using hij)
  have hregSorted : ∀ i, IsRegularPoint (e ω) (u (Tuple.sort u i)) := by
    intro i
    exact hreg (Tuple.sort u i)
  have hminSorted : ∀ i j, i < j →
      ∃ m : I, u (Tuple.sort u i) < m ∧ m < u (Tuple.sort u j) ∧
        ∀ v : I, u (Tuple.sort u i) ≤ v → v ≤ u (Tuple.sort u j) →
          v ≠ m → e ω m < e ω v := by
    intro i j hij
    exact hmin (Tuple.sort u i) (Tuple.sort u j)
      (strictMono_tuple_sort_of_injective hu hij)
  have horderSorted : ∀ i j, i < j →
      (ExcPrec (e ω) (s ω) (u (Tuple.sort u i)) (u (Tuple.sort u j)) ↔
        excPsi (e ω) (s ω) (u (Tuple.sort u i)) < excPsi (e ω) (s ω) (u (Tuple.sort u j))) := by
    intro i j _
    exact horder (Tuple.sort u i) (Tuple.sort u j)
  have hy : Function.Injective fun i => excPsi (e ω) (s ω) (u i) := by
    intro i j hij
    by_contra hneij
    have htimeNe : u i ≠ u j := fun heq => hneij (hu (by simpa [u] using heq))
    rcases lt_or_gt_of_ne htimeNe with htime | htime
    · obtain ⟨m, hm₁, hm₂, hmstrict⟩ := hmin i j htime
      have hmpt : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑(e ω)) (u i) (u j) m :=
        ⟨hm₁, hm₂, hmstrict⟩
      obtain ⟨sg, hsg⟩ := LISPowerLaw.Setup.W3Perm.exists_minSign (⇑(e ω)) (s ω) hmpt
      cases sg with
      | plus =>
          have hex : ExcPrec (e ω) (s ω) (u i) (u j) :=
            Or.inl ((LISPowerLaw.Setup.W3Perm.minBetween_iff hmpt _).2 hsg)
          have hlt := (horder i j).mp hex
          exact (not_lt_of_ge (le_of_eq hij.symm)) hlt
      | minus =>
          have hex : ExcPrec (e ω) (s ω) (u j) (u i) :=
            Or.inr ((LISPowerLaw.Setup.W3Perm.minBetween_iff hmpt _).2 hsg)
          have hlt := (horder j i).mp hex
          exact (not_lt_of_ge (le_of_eq hij)) hlt
    · obtain ⟨m, hm₁, hm₂, hmstrict⟩ := hmin j i htime
      have hmpt : LISPowerLaw.Setup.W3Perm.IsMinPt (⇑(e ω)) (u j) (u i) m :=
        ⟨hm₁, hm₂, hmstrict⟩
      obtain ⟨sg, hsg⟩ := LISPowerLaw.Setup.W3Perm.exists_minSign (⇑(e ω)) (s ω) hmpt
      cases sg with
      | plus =>
          have hex : ExcPrec (e ω) (s ω) (u j) (u i) :=
            Or.inl ((LISPowerLaw.Setup.W3Perm.minBetween_iff hmpt _).2 hsg)
          have hlt := (horder j i).mp hex
          exact (not_lt_of_ge (le_of_eq hij)) hlt
      | minus =>
          have hex : ExcPrec (e ω) (s ω) (u i) (u j) :=
            Or.inr ((LISPowerLaw.Setup.W3Perm.minBetween_iff hmpt _).2 hsg)
          have hlt := (horder i j).mp hex
          exact not_lt_of_ge (le_of_eq hij.symm) hlt
  have hnum := sampledGraph_cliqueNum_eq_permLIS_of_goodSample
    (e ω) (s ω) u hu hregSorted hminSorted horderSorted hy
  simpa [u] using hnum

/-- For every finite sample, flipping the signs complements the sampled graph almost surely. -/
theorem ae_sampledGraph_flip_eq_compl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P)
    (hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0)
    (hR4 : ∀ᵐ ω ∂P, HasR4Minimum (e ω)) (n : ℕ) :
    ∀ᵐ ω ∂P,
      sampledGraph (cographon (e ω) (flipSigns (s ω))) (fun i : Fin n => U i ω) =
        (sampledGraph (cographon (e ω) (s ω)) (fun i : Fin n => U i ω))ᶜ := by
  have hregAll : ∀ᵐ ω ∂P, ∀ i : ℕ, IsRegularPoint (e ω) (U i ω) := by
    rw [ae_all_iff]
    exact fun i => ae_sampled_point_regular e s U he hs hU hU_ind hR1 i
  have hneAll : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → U i ω ≠ U j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun _ h => (h rfl).elim
    · filter_upwards [ae_iid_coordinates_ne U hU hij] with ω hne
      exact fun _ => hne
  have hminAll : ∀ᵐ ω ∂P, ∀ i j : ℕ,
      (U i ω < U j ω → ∃ m : I, U i ω < m ∧ m < U j ω ∧
        ∀ v : I, U i ω ≤ v → v ≤ U j ω → v ≠ m → e ω m < e ω v) ∧
      (U j ω < U i ω → ∃ m : I, U j ω < m ∧ m < U i ω ∧
        ∀ v : I, U j ω ≤ v → v ≤ U i ω → v ≠ m → e ω m < e ω v) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun ω => ⟨
        fun hlt => (lt_irrefl _ hlt).elim,
        fun hlt => (lt_irrefl _ hlt).elim⟩
    · filter_upwards [ae_uniqueMin_iid_pair e s U he hs hU hU_ind hR4 hij,
        ae_uniqueMin_iid_pair e s U he hs hU hU_ind hR4 (Ne.symm hij)] with ω h₁ h₂
      exact ⟨h₁, h₂⟩
  filter_upwards [hregAll, hneAll, hminAll] with ω hreg hne hmin
  let u : Fin n → I := fun i => U i ω
  let G := sampledGraph (cographon (e ω) (s ω)) u
  let G' := sampledGraph (cographon (e ω) (flipSigns (s ω))) u
  have hgraph : G' = Gᶜ := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [G, G']
    · have hidx : i.val ≠ j.val := by
        intro hidx
        apply hij
        exact Fin.ext hidx
      have htime : u i ≠ u j := by
        simpa [u] using hne i.val j.val hidx
      have hminPair : (u i < u j → ∃ m : I, u i < m ∧ m < u j ∧
          ∀ v : I, u i ≤ v → v ≤ u j → v ≠ m → e ω m < e ω v) ∧
        (u j < u i → ∃ m : I, u j < m ∧ m < u i ∧
          ∀ v : I, u j ≤ v → v ≤ u i → v ≠ m → e ω m < e ω v) := by
        simpa [u] using hmin i.val j.val
      have hrel := cographonRel_flip_iff_not_of_pair (e ω) (s ω) htime
        (hreg i.val) (hreg j.val) hminPair
      change (i ≠ j ∧ cographonRel (e ω) (flipSigns (s ω)) (u i) (u j)) ↔
        (i ≠ j ∧ ¬ (i ≠ j ∧ cographonRel (e ω) (s ω) (u i) (u j)))
      simp [hij, hrel]
  simpa [G, G', u] using hgraph

/-- The independent-set gate follows by applying the clique gate to the flipped-sign graph and
identifying that graph with the complement of the original sampled graph. -/
theorem ae_independent_pathwise_of_R1_R4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P)
    (hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0)
    (hR4 : ∀ᵐ ω ∂P, HasR4Minimum (e ω)) :
    ∀ n, ∀ᵐ ω ∂P,
      (sampledGraph (cographon (e ω) (s ω)) (fun i : Fin n => U i ω)).indepNum =
        permLIS (inducedPerm fun i : Fin n =>
          (U i ω, excPsi (e ω) (flipSigns (s ω)) (U i ω))) := by
  have hflip : Measurable (flipSigns) := by
    apply measurable_pi_iff.2
    intro i
    change Measurable (flipSign ∘ fun s : ℕ → Sign => s i)
    exact (Measurable.of_discrete (f := flipSign)).comp (measurable_pi_apply i)
  have hs' : AEMeasurable (fun ω => flipSigns (s ω)) P :=
    hflip.comp_aemeasurable hs
  have hInd' : IndepFun (fun ω => (e ω, flipSigns (s ω))) (fun ω i => U i ω) P := by
    have hmap : Measurable fun a : C(I, ℝ) × (ℕ → Sign) =>
        (a.1, flipSigns a.2) := measurable_fst.prodMk (hflip.comp measurable_snd)
    exact hU_ind.comp hmap measurable_id
  have hclique := ae_clique_pathwise_of_R1_R4 e (fun ω => flipSigns (s ω)) U
    he hs' hU hInd' hR1 hR4
  intro n
  filter_upwards [hclique n, ae_sampledGraph_flip_eq_compl e s U he hs hU hU_ind hR1 hR4 n]
    with ω hclique' hcomp
  let G := sampledGraph (cographon (e ω) (s ω)) (fun i : Fin n => U i ω)
  calc
    G.indepNum = Gᶜ.cliqueNum := (SimpleGraph.cliqueNum_compl (G := G)).symm
    _ = (sampledGraph (cographon (e ω) (flipSigns (s ω)))
        (fun i : Fin n => U i ω)).cliqueNum :=
      congrArg SimpleGraph.cliqueNum hcomp.symm
    _ = permLIS (inducedPerm fun i : Fin n =>
        (U i ω, excPsi (e ω) (flipSigns (s ω)) (U i ω))) := hclique'


end LISPowerLaw.Proofs.Lemma22

end
