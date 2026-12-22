module

public import Mathlib
public import LISPowerLaw.Proofs.LowerBoundCells.T169
public import LISPowerLaw.Proofs.ChildLaw.T175Stopping

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The first finitely many coordinates of an iid uniform sequence have product-uniform law. -/
theorem hasLaw_finTagProjection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (V : Ω → ℕ → I)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P) :
    HasLaw (fun ω (i : Fin n) => V ω i.val)
      (Measure.pi fun _ : Fin n => (volume : Measure I)) P := by
  let ev : (ℕ → I) → (Fin n → I) := fun w i => w i.val
  have hev : Measurable ev := by fun_prop
  have hmap : (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))).map ev =
      Measure.pi (fun _ : Fin n => (volume : Measure I)) := by
    dsimp [ev]
    rw [Measure.map_infinitePi_infinitePi_of_inj
      (f := fun i : Fin n => i.val) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hevLaw : HasLaw ev
      (Measure.pi fun _ : Fin n => (volume : Measure I))
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) :=
    ⟨hev.aemeasurable, hmap⟩
  have hcomp := hevLaw.comp hV
  simpa [Function.comp_def, ev] using hcomp

/-- Independence from an infinite tag sequence passes to each finite coordinate projection. -/
theorem indepFun_finTagProjection {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} (Z : Ω → X) (V : Ω → ℕ → I)
    (hZV : IndepFun Z V P) (n : ℕ) :
    IndepFun Z (fun ω (i : Fin n) => V ω i.val) P := by
  let ev : (ℕ → I) → (Fin n → I) := fun w i => w i.val
  have hev : Measurable ev := by fun_prop
  have hcomp := IndepFun.comp hZV measurable_id hev
  simpa [Function.comp_def, ev] using hcomp

/-- The excursion and sign data are independent of the distinguished split tag together with
any fixed finite block of the independent uniform tags. -/
theorem indepFun_pathSigns_split_finTags {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (V : Ω → ℕ → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) V P) :
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω => (T ω, fun i : Fin n => V ω i.val)) P := by
  let X : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  let XTS : (I → ℝ) × ((ℕ → Sign) × I) → I × ((I → ℝ) × (ℕ → Sign)) :=
    fun z => (z.2.2, (z.1, z.2.1))
  have hX : AEMeasurable X P := by
    exact (measurable_pi_iff.2 he_meas).aemeasurable.prodMk hs.aemeasurable
  have hVfin : HasLaw (fun ω (i : Fin n) => V ω i.val)
      (Measure.pi fun _ : Fin n => (volume : Measure I)) P :=
    hasLaw_finTagProjection V hV
  have hVfin_meas : AEMeasurable (fun ω (i : Fin n) => V ω i.val) P :=
    hVfin.aemeasurable
  have hTmeas : AEMeasurable T P := hT.aemeasurable
  have hPairV : IndepFun (fun ω => (T ω, X ω))
      (fun ω (i : Fin n) => V ω i.val) P := by
    have hReassoc : Measurable XTS := by fun_prop
    have hIndep := IndepFun.comp hTV hReassoc measurable_id
    have hProj := indepFun_finTagProjection (fun ω => (T ω, X ω)) V hIndep n
    simpa [X, XTS, Function.comp_def] using hProj
  have hTX : IndepFun T X P := by
    simpa [X] using hTind
  have hRearranged := LISPowerLaw.Proofs.LowerBoundCells.indepFun_pair_left_right_of_pair_indep
    P T X (fun ω (i : Fin n) => V ω i.val) hTmeas hX hVfin_meas hTX hPairV
  exact hRearranged.symm

/-- Reindex the split tag and the finite iid block as a tag vector indexed by `Fin (n + 1)`. -/
noncomputable def finiteTagFamily {Ω : Type*} {n : ℕ}
    (T : Ω → I) (V : Ω → Fin n → I) : Ω → Fin (n + 1) → I :=
  fun ω => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => I) 0).symm
    (T ω, V ω)

/-- The reindexed finite tag vector has the exact product-uniform law required by T128. -/
theorem hasLaw_finiteTagFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (T : Ω → I) (V : Ω → Fin n → I)
    (hT : HasLaw T (volume : Measure I) P)
    (hV : HasLaw V (Measure.pi fun _ : Fin n => (volume : Measure I)) P)
    (hTV : IndepFun T V P) :
    HasLaw (finiteTagFamily T V)
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => I) 0
  have hpair : HasLaw (fun ω => (T ω, V ω))
      ((volume : Measure I).prod (Measure.pi fun _ : Fin n => (volume : Measure I))) P :=
    hTV.hasLaw_prod hT hV
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure I)) (0 : Fin (n + 1))
  have heq : HasLaw e.symm (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I))
      ((volume : Measure I).prod (Measure.pi fun j : Fin n => (volume : Measure I))) := by
    refine ⟨e.symm.measurable.aemeasurable, ?_⟩
    have hmeasure := hmp.symm.map_eq
    simpa [e] using hmeasure
  have hcomp := heq.comp hpair
  change HasLaw (fun ω => e.symm (T ω, V ω))
    (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P
  exact hcomp

/-- The first coordinate of the reindexed vector is the distinguished split tag. -/
theorem finiteTagFamily_zero {Ω : Type*} {n : ℕ} (T : Ω → I) (V : Ω → Fin n → I)
    (ω : Ω) : finiteTagFamily T V ω 0 = T ω := by
  simp [finiteTagFamily]

/-- The remaining coordinates of the reindexed vector are the original finite tag block. -/
theorem finiteTagFamily_succ {Ω : Type*} {n : ℕ} (T : Ω → I) (V : Ω → Fin n → I)
    (ω : Ω) (i : Fin n) : finiteTagFamily T V ω i.succ = V ω i := by
  simp [finiteTagFamily]

/-- The distinguished tag and a finite block of the iid tags have joint product-uniform law. -/
theorem hasLaw_splitTag_finTagPair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : Ω → ℕ → I)
    (hT : HasLaw T (volume : Measure I) P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) V P) :
    HasLaw (fun ω => (T ω, fun i : Fin n => V ω i.val))
      ((volume : Measure I).prod (Measure.pi fun _ : Fin n => (volume : Measure I))) P := by
  have hTV' : IndepFun T V P := by
    have hproj := IndepFun.comp hTV (by fun_prop :
      Measurable (fun z : (I → ℝ) × ((ℕ → Sign) × I) => z.2.2)) measurable_id
    change IndepFun T V P at hproj
    exact hproj
  have hTfin : IndepFun T (fun ω (i : Fin n) => V ω i.val) P :=
    indepFun_finTagProjection T V hTV' n
  have hVfin : HasLaw (fun ω (i : Fin n) => V ω i.val)
      (Measure.pi fun _ : Fin n => (volume : Measure I)) P :=
    hasLaw_finTagProjection V hV
  exact hTfin.hasLaw_prod hT hVfin

/-- The distinguished tag and finite iid block, reindexed in T128 order, have product-uniform
law on `Fin (n + 1)`. -/
theorem hasLaw_T175_finiteTagFamily {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : Ω → ℕ → I)
    (hT : HasLaw T (volume : Measure I) P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) V P) :
    HasLaw (finiteTagFamily T (fun ω (i : Fin n) => V ω i.val))
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P := by
  have hVfin := hasLaw_finTagProjection (n := n) V hV
  have hPair := hasLaw_splitTag_finTagPair (n := n) e s T V hT hV hTV
  have hTfin : IndepFun T (fun ω (i : Fin n) => V ω i.val) P :=
    (indepFun_iff_hasLaw_prodMk_prod hT hVfin).2 hPair
  exact hasLaw_finiteTagFamily T (fun ω (i : Fin n) => V ω i.val) hT hVfin hTfin

/-- The finite T128 tag vector is independent of the excursion path and sign sequence. -/
theorem indepFun_finiteTagFamily_pathSigns {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (V : Ω → ℕ → I) (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) V P) :
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (finiteTagFamily T (fun ω (i : Fin n) => V ω i.val)) P := by
  let Vfin : Ω → Fin n → I := fun ω i => V ω i.val
  let pairToTags : I × (Fin n → I) → Fin (n + 1) → I :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => I) 0).symm
  have hXU := indepFun_pathSigns_split_finTags (n := n) p e s T V he_meas hs hT hTind hV hTV
  have hpairToTags : Measurable pairToTags := by fun_prop
  have hcomp := IndepFun.comp hXU measurable_id hpairToTags
  change IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
    (fun ω => pairToTags (T ω, Vfin ω)) P
  exact hcomp

/-- Replace a finite product-uniform tag vector on a null set so every coordinate is interior,
while retaining its law and independence from the excursion and sign data. -/
theorem exists_interior_finite_uniform_tag_version {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (U : Ω → Fin k → I)
    (hUmeas : Measurable U)
    (hU : HasLaw U (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (X : Ω → X) (hXU : IndepFun X U P) :
    ∃ U' : Ω → Fin k → I, Measurable U' ∧
      HasLaw U' (Measure.pi fun _ : Fin k => (volume : Measure I)) P ∧
      IndepFun X U' P ∧ U =ᵐ[P] U' ∧ ∀ ω i, U' ω i ∈ Set.Ioo (0 : I) 1 := by
  let interiorize : I → I := fun x =>
    if x ∈ Set.Ioo (0 : I) 1 then x else ⟨1 / 2, by norm_num⟩
  have hinteriorize : Measurable interiorize := by
    apply Measurable.ite (isOpen_Ioo.measurableSet.preimage measurable_id)
      measurable_id measurable_const
  have hUcoord (i : Fin k) : HasLaw (fun ω => U ω i) (volume : Measure I) P := by
    exact (MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin k => (volume : Measure I)) i).comp_hasLaw hU
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin k, U ω i ∈ Set.Ioo (0 : I) 1 :=
    ae_finTags_interior_of_hasLaw (fun i ω => U ω i) hUcoord
  let U' : Ω → Fin k → I := fun ω i => interiorize (U ω i)
  have hU'meas : Measurable U' := by
    apply measurable_pi_iff.2
    intro i
    exact hinteriorize.comp ((measurable_pi_apply i).comp hUmeas)
  have hEq : U =ᵐ[P] U' := by
    filter_upwards [hae] with ω hω
    funext i
    change U ω i =
      (if U ω i ∈ Set.Ioo (0 : I) 1 then U ω i else ⟨1 / 2, by norm_num⟩)
    rw [ite_eq_left (hω i)]
  have hU'law : HasLaw U' (Measure.pi fun _ : Fin k => (volume : Measure I)) P :=
    hU.congr hEq.symm
  have hXU' : IndepFun X U' P := hXU.congr Filter.EventuallyEq.rfl hEq
  refine ⟨U', hU'meas, hU'law, hXU', hEq, ?_⟩
  intro ω i
  by_cases hi : U ω i ∈ Set.Ioo (0 : I) 1
  · change (if U ω i ∈ Set.Ioo (0 : I) 1 then U ω i else ⟨1 / 2, by norm_num⟩) ∈ _
    rw [ite_eq_left hi]
    exact hi
  · change (if U ω i ∈ Set.Ioo (0 : I) 1 then U ω i else ⟨1 / 2, by norm_num⟩) ∈ _
    rw [ite_eq_right hi]
    constructor
    · change (0 : ℝ) < (1 / 2 : ℝ)
      norm_num
    · change (1 / 2 : ℝ) < (1 : ℝ)
      norm_num

/-- T175's distinguished tag and iid sequence admit a measurable finite T128 tag vector which is
everywhere interior and preserves the required product law and independence. -/
theorem exists_T175_finiteTagFamily_goodVersion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : Ω → ℕ → I)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) V P)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) :
    ∃ U : Ω → Fin (n + 1) → I, Measurable U ∧
      HasLaw U (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P ∧
      IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P ∧
      finiteTagFamily T (fun ω (i : Fin n) => V ω i.val) =ᵐ[P] U ∧
      ∀ ω i, U ω i ∈ Set.Ioo (0 : I) 1 := by
  let Uraw := finiteTagFamily T (fun ω (i : Fin n) => V ω i.val)
  have hUraw : HasLaw Uraw (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P :=
    hasLaw_T175_finiteTagFamily e s T V hT hV hTV
  have hXUraw : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) Uraw P :=
    indepFun_finiteTagFamily_pathSigns p e s T V he_meas hs hT hTind hV hTV
  let Umeas := hUraw.aemeasurable.mk Uraw
  have hUmeas : Measurable Umeas := hUraw.aemeasurable.measurable_mk
  have hUeq : Uraw =ᵐ[P] Umeas := hUraw.aemeasurable.ae_eq_mk
  have hUmeasLaw : HasLaw Umeas
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P := hUraw.congr hUeq.symm
  have hXUmeas : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) Umeas P :=
    hXUraw.congr Filter.EventuallyEq.rfl hUeq
  obtain ⟨U, hUmeas', hUlaw', hXU', hUeq', hinterior⟩ :=
    exists_interior_finite_uniform_tag_version Umeas hUmeas hUmeasLaw
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) hXUmeas
  refine ⟨U, hUmeas', hUlaw', hXU', hUeq.trans hUeq', hinterior⟩

end LISPowerLaw.Proofs.ChildLaw

end
