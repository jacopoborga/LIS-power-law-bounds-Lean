module

public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Proofs.LawTransfer.MeasurableSort
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.Setup.W3Perm.Main

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.LawTransfer

open LISPowerLaw

def increasingFamily {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → perm i < perm j

/-- Some index set attains the finite supremum defining the LIS length. -/
theorem exists_longestIncreasingFinset {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n),
      (∀ i ∈ S, ∀ j ∈ S, i < j → perm i < perm j) ∧ S.card = permLIS perm := by
  classical
  have hnon : (increasingFamily perm).Nonempty := ⟨∅, by simp [increasingFamily]⟩
  obtain ⟨S, hS, hcard⟩ :=
    Finset.exists_mem_eq_sup (increasingFamily perm) hnon Finset.card
  refine ⟨S, ?_, ?_⟩
  · simpa [increasingFamily] using hS
  · simpa [permLIS, increasingFamily] using hcard.symm

/-- A fixed longest increasing index set for a finite permutation. -/
noncomputable def longestIncreasingFinset {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    Finset (Fin n) := Classical.choose (exists_longestIncreasingFinset perm)

theorem longestIncreasingFinset_spec {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    (∀ i ∈ longestIncreasingFinset perm, ∀ j ∈ longestIncreasingFinset perm,
      i < j → perm i < perm j) ∧
    (longestIncreasingFinset perm).card = permLIS perm := by
  exact Classical.choose_spec (exists_longestIncreasingFinset perm)

/-- The chosen increasing ranks, returned to their original sample labels. -/
noncomputable def lisIndexChoiceFinset {n : ℕ} (z : Fin n → I × I) : Finset (Fin n) :=
  (longestIncreasingFinset (inducedPerm z)).map
    (Tuple.sort (fun i : Fin n => (z i).1)).toEmbedding

theorem lisIndexChoiceFinset_card {n : ℕ} (z : Fin n → I × I) :
    (lisIndexChoiceFinset z).card = permLIS (inducedPerm z) := by
  simp [lisIndexChoiceFinset, longestIncreasingFinset_spec]

/-- An iid uniform finite sample has no repeated first coordinates almost surely. -/
theorem ae_injective_uniformFinSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P) (n : ℕ) :
    ∀ᵐ ω ∂P, Function.Injective (fun i : Fin n => U i ω) := by
  change ∀ᵐ ω ∂P, ∀ i j : Fin n, U i ω = U j ω → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases h : i = j
  · simp [h]
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun hv => h (Fin.ext hv)
    have hne := LISPowerLaw.Proofs.Lemma22.ae_iid_coordinates_ne U hU hval
    filter_upwards [hne] with ω hω
    intro hij
    exact (hω hij).elim

/-- If a measurable map preserves the uniform law, two distinct iid uniform coordinates
remain unequal almost surely after applying that map. -/
theorem ae_iid_map_coordinates_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (f : I → I) (hf : Measurable f) (hflaw : (volume : Measure I).map f = volume)
    {i j : ℕ} (hij : i ≠ j) : ∀ᵐ ω ∂P, f (U i ω) ≠ f (U j ω) := by
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hpairLaw : HasLaw (fun v : ℕ → I => (v i, v j)) (volume.prod volume) Pi := by
    refine ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => (volume : Measure I)) hij
  let F : I × I → I × I := Prod.map f f
  have hF : Measurable F := (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  have hF_law : (volume.prod volume).map F = volume.prod volume := by
    change (volume.prod volume).map (Prod.map f f) = volume.prod volume
    rw [← Measure.map_prod_map (volume : Measure I) (volume : Measure I) hf hf, hflaw]
  have hpair : HasLaw (fun ω => (f (U i ω), f (U j ω))) (volume.prod volume) P := by
    have hraw : HasLaw (fun ω => (U i ω, U j ω)) (volume.prod volume) P := by
      convert hpairLaw.comp hU using 1
      rfl
    refine ⟨hF.comp_aemeasurable hraw.aemeasurable, ?_⟩
    have hFraw : AEMeasurable F (P.map (fun ω => (U i ω, U j ω))) := by
      rw [hraw.map_eq]
      exact hF.aemeasurable
    change P.map (F ∘ fun ω => (U i ω, U j ω)) = volume.prod volume
    rw [← hFraw.map_map_of_aemeasurable hraw.aemeasurable, hraw.map_eq, hF_law]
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
  rw [hpair.ae_iff hne]
  exact hae

/-- A separable permuton has uniform image under its excursion-coordinate map. -/
theorem map_excPsi_volume_of_isPermuton {f : I → ℝ} {s : ℕ → Sign}
    (hperm : IsPermuton (sepPermuton f s)) :
    (volume : Measure I).map (excPsi f s) = volume := by
  have hg : Measurable fun t : I => (t, excPsi f s t) :=
    measurable_id.prodMk (LISPowerLaw.measurable_excPsi f s)
  calc
    (volume : Measure I).map (excPsi f s) = (sepPermuton f s).map Prod.snd := by
      rw [sepPermuton, Measure.map_map measurable_snd hg]
      rfl
    _ = volume := hperm.2.2
/-- Brownian excursion paths produce a separable permuton almost surely. -/
theorem ae_sepPermuton_isPermuton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, IsPermuton (sepPermuton (e ω) (s ω)) := by
  have hreg := LISPowerLaw.Proofs.Regularity.ae_uniqueMin_of_isBrownianExcursion he_meas he
  filter_upwards [hreg] with ω hω
  exact LISPowerLaw.Setup.W3Perm.isPermuton_sepPermuton_of_ae_regular
    (e ω) (s ω) hω

/-- The sigma-algebra generated by a continuous-path-valued variable is the same as that
generated by all of its evaluations. -/
theorem comap_continuousPath_eq_raw {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) :
    (inferInstance : MeasurableSpace C(I, ℝ)).comap e =
      MeasurableSpace.pi.comap (fun ω t => e ω t) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.pi, MeasurableSpace.comap_comp]
  rfl

/-- Replacing the raw path by its continuous-path value preserves the generated sigma-algebra
of the excursion/sign state. -/
theorem comap_excursionSign_eq_raw {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) :
    (inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap
        (fun ω => (e ω, s ω)) =
      (MeasurableSpace.pi.prod inferInstance).comap
        (fun ω => ((fun t => e ω t), s ω)) := by
  change ((inferInstance : MeasurableSpace C(I, ℝ)).prod
      (inferInstance : MeasurableSpace (ℕ → Sign))).comap (fun ω => (e ω, s ω)) =
    (MeasurableSpace.pi.prod (inferInstance : MeasurableSpace (ℕ → Sign))).comap
      (fun ω => ((fun t => e ω t), s ω))
  rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk,
    comap_continuousPath_eq_raw]
/-- The path/sign/sample sigma-algebra identity in the right-associated tuple form used by the
Step 1 gate statement. -/
theorem comap_excursionSignFin_right_eq_raw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → Fin n → I) :
    (inferInstance : MeasurableSpace (C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)))).comap
        (fun ω => (e ω, (s ω, U ω))) =
      (inferInstance : MeasurableSpace ((I → ℝ) × ((ℕ → Sign) × (Fin n → I)))).comap
        (fun ω => ((fun t => e ω t), (s ω, U ω))) := by
  change ((inferInstance : MeasurableSpace C(I, ℝ)).prod
      (inferInstance : MeasurableSpace ((ℕ → Sign) × (Fin n → I)))).comap
      (fun ω => (e ω, (s ω, U ω))) =
    (MeasurableSpace.pi.prod
      (inferInstance : MeasurableSpace ((ℕ → Sign) × (Fin n → I)))).comap
      (fun ω => ((fun t => e ω t), (s ω, U ω)))
  rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk,
    comap_continuousPath_eq_raw]

/-- Independence from the raw evaluation process also gives independence from the
continuous-path-valued excursion/sign state. -/
theorem indepFun_continuousState_of_raw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (h : IndepFun (fun ω => ((fun t => e ω t), s ω)) (fun ω i => U i ω) P) :
    IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P := by
  change Indep
    ((inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap
      (fun ω => (e ω, s ω)))
    ((inferInstance : MeasurableSpace (ℕ → I)).comap (fun ω i => U i ω)) P
  rw [comap_excursionSign_eq_raw]
  exact h

theorem lisIndexChoiceFinset_increasing {n : ℕ} (z : Fin n → I × I)
    (hx : Function.Injective fun i => (z i).1)
    (hy : Function.Injective fun i => (z i).2) :
    ∀ i ∈ lisIndexChoiceFinset z, ∀ j ∈ lisIndexChoiceFinset z,
      (z i).1 < (z j).1 → (z i).2 < (z j).2 := by
  intro i hi j hj hxy
  obtain ⟨a, ha, hai⟩ := Finset.mem_map.mp hi
  obtain ⟨b, hb, hbj⟩ := Finset.mem_map.mp hj
  let sx : Equiv.Perm (Fin n) := Tuple.sort (fun k => (z k).1)
  have ha' : a = sx.symm i := by
    apply sx.injective
    simpa [sx] using congrArg sx hai
  have hb' : b = sx.symm j := by
    apply sx.injective
    simpa [sx] using congrArg sx hbj
  have hab : sx.symm i < sx.symm j :=
    (LISPowerLaw.Proofs.Lemma22.tuple_sort_symm_lt_iff_of_injective hx i j).2 hxy
  have hperm : inducedPerm z (sx.symm i) < inducedPerm z (sx.symm j) := by
    have hlong := (longestIncreasingFinset_spec (inducedPerm z)).1
      (sx.symm i) (by simpa [ha'] using ha) (sx.symm j) (by simpa [hb'] using hb) hab
    exact hlong
  have hylt : (Tuple.sort (fun k : Fin n => (z k).2)).symm i <
      (Tuple.sort (fun k : Fin n => (z k).2)).symm j := by
    simpa [inducedPerm, sx] using hperm
  exact (LISPowerLaw.Proofs.Lemma22.tuple_sort_symm_lt_iff_of_injective hy i j).1 hylt

/-- The selected finite set is an increasing subsequence of maximal size whenever both
coordinates of the sample are distinct. -/
theorem lisIndexChoiceFinset_correct {n : ℕ} (z : Fin n → I × I)
    (hx : Function.Injective fun i => (z i).1)
    (hy : Function.Injective fun i => (z i).2) :
    (∀ i ∈ (lisIndexChoiceFinset z : Set (Fin n)),
      ∀ j ∈ (lisIndexChoiceFinset z : Set (Fin n)),
        (z i).1 < (z j).1 → (z i).2 < (z j).2) ∧
    Set.ncard (lisIndexChoiceFinset z : Set (Fin n)) = permLIS (inducedPerm z) := by
  refine ⟨lisIndexChoiceFinset_increasing z hx hy, ?_⟩
  simp [Set.ncard_coe_finset, lisIndexChoiceFinset_card]

/-- The random canonical choice has the Step 1 order and size properties once the two sample
coordinates are almost surely distinct. -/
theorem ae_lisIndexChoiceSet_correct_of_coordinate_injective {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (Z : Ω → Fin n → I × I)
    (hx : ∀ᵐ ω ∂P, Function.Injective fun i => (Z ω i).1)
    (hy : ∀ᵐ ω ∂P, Function.Injective fun i => (Z ω i).2) :
    ∀ᵐ ω ∂P,
      (∀ i ∈ (lisIndexChoiceFinset (Z ω) : Set (Fin n)),
        ∀ j ∈ (lisIndexChoiceFinset (Z ω) : Set (Fin n)),
          (Z ω i).1 < (Z ω j).1 → (Z ω i).2 < (Z ω j).2) ∧
      Set.ncard (lisIndexChoiceFinset (Z ω) : Set (Fin n)) = permLIS (inducedPerm (Z ω)) := by
  filter_upwards [hx, hy] with ω hxω hyω
  exact lisIndexChoiceFinset_correct (Z ω) hxω hyω

theorem measurable_lisIndexChoiceFinset (n : ℕ) :
    Measurable (lisIndexChoiceFinset : (Fin n → I × I) → Finset (Fin n)) := by
  classical
  rw [measurable_finset_iff]
  intro i
  let x : (Fin n → I × I) → (Fin n → I) := fun z j => (z j).1
  have hx : Measurable x := measurable_pi_iff.2 fun j =>
    measurable_fst.comp (measurable_pi_apply j)
  have hset : {z : Fin n → I × I | i ∈ lisIndexChoiceFinset z} =
      ⋃ perm : Equiv.Perm (Fin n), ⋃ sx : Equiv.Perm (Fin n),
        {z | inducedPerm z = perm ∧ Tuple.sort (x z) = sx ∧
          sx.symm i ∈ longestIncreasingFinset perm} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hi
      obtain ⟨a, ha, hai⟩ := Finset.mem_map.mp hi
      refine ⟨inducedPerm z, Tuple.sort (x z), ?_⟩
      refine ⟨rfl, rfl, ?_⟩
      have hai' : (Tuple.sort (x z)).symm i = a := by
        change (Tuple.sort (x z)) a = i at hai
        calc
          (Tuple.sort (x z)).symm i = (Tuple.sort (x z)).symm ((Tuple.sort (x z)) a) := by rw [hai]
          _ = a := (Tuple.sort (x z)).symm_apply_apply a
      simpa [hai'] using ha
    · rintro ⟨perm, sx, rfl, hsx, hmem⟩
      rw [lisIndexChoiceFinset, hsx]
      exact Finset.mem_map.mpr ⟨sx.symm i, hmem, by simp⟩
  apply (measurableSet_setOfPred).1
  rw [hset]
  exact MeasurableSet.iUnion fun perm => MeasurableSet.iUnion fun sx => by
    by_cases hmem : sx.symm i ∈ longestIncreasingFinset perm
    · apply measurableSet_setOfPred.mpr
      have hp : Measurable fun z : Fin n → I × I => inducedPerm z = perm :=
        measurableSet_setOfPred.mp (measurableSet_inducedPerm_fiber n perm)
      have hsx : Measurable fun z : Fin n → I × I => Tuple.sort (x z) = sx :=
        measurableSet_setOfPred.mp ((measurableSet_tupleSort_fiber n sx).preimage hx)
      simpa [hmem] using hp.and hsx
    · simp [hmem]

/-- The canonical longest-subsequence choice is measurable from the excursion, signs, and
finite uniform sample, before pulling it back to a probability space. -/
theorem measurable_lisIndexChoiceFinset_of_pathData (n : ℕ) :
    Measurable (fun q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) =>
      lisIndexChoiceFinset (fun i =>
        (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i)))) := by
  let sample : ((C(I, ℝ) × (ℕ → Sign)) × (Fin n → I)) → (Fin n → I × I) :=
    fun q i => (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))
  have hsample : Measurable sample := by
    apply measurable_pi_iff.2
    intro i
    have harg : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) =>
        ((q.1, q.2 i)) := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hsecond : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) =>
        excPsi (⇑q.1.1) q.1.2 (q.2 i) :=
      LISPowerLaw.Setup.measurable_excPsi_joint.comp harg
    exact (measurable_pi_apply i).comp measurable_snd |>.prodMk hsecond
  exact (measurable_lisIndexChoiceFinset n).comp hsample

/-- The chosen index set has measurable fibers as a set-valued choice on path data. -/
theorem measurable_lisIndexChoiceSet_of_pathData (n : ℕ)
    (S : Set (Fin n)) :
    MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) |
      (lisIndexChoiceFinset (fun i =>
        (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))) : Set (Fin n)) = S} := by
  have hrewrite :
      {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) |
        (lisIndexChoiceFinset (fun i =>
          (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))) : Set (Fin n)) = S} =
      ⋃ T : Finset (Fin n),
        {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) | lisIndexChoiceFinset (fun i =>
          (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))) = T ∧ (T : Set (Fin n)) = S} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨lisIndexChoiceFinset (fun i =>
        (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))), rfl, h⟩
    · rintro ⟨T, hT, hTS⟩
      simpa only [hT] using hTS
  rw [hrewrite]
  apply MeasurableSet.iUnion
  intro T
  by_cases hTS : (T : Set (Fin n)) = S
  · have hT : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) |
        lisIndexChoiceFinset (fun i =>
          (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))) = T} := by
      exact (measurable_lisIndexChoiceFinset_of_pathData n) (MeasurableSet.singleton T)
    simpa [hTS] using hT
  · simp [hTS]
/-- Measurability of the selected set for the right-associated tuple form in the Step 1 gate. -/
theorem measurable_lisIndexChoiceSet_comap_raw_right {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → Fin n → I)
    (S : Set (Fin n)) :
    MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t), (s ω, U ω))) inferInstance]
      {ω | (lisIndexChoiceFinset (fun i =>
        (U ω i, excPsi (e ω) (s ω) (U ω i))) : Set (Fin n)) = S} := by
  let source : Ω → C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) :=
    fun ω => (e ω, (s ω, U ω))
  let raw : Ω → (I → ℝ) × ((ℕ → Sign) × (Fin n → I)) :=
    fun ω => ((fun t => e ω t), (s ω, U ω))
  have hleft : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (Fin n → I) |
      (lisIndexChoiceFinset (fun i =>
        (q.2 i, excPsi (⇑q.1.1) q.1.2 (q.2 i))) : Set (Fin n)) = S} :=
    measurable_lisIndexChoiceSet_of_pathData n S
  have hassoc : Measurable fun q : C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) =>
      ((q.1, q.2.1), q.2.2) := by fun_prop
  have hright : MeasurableSet {q : C(I, ℝ) × ((ℕ → Sign) × (Fin n → I)) |
      (lisIndexChoiceFinset (fun i =>
        (q.2.2 i, excPsi (⇑q.1) q.2.1 (q.2.2 i))) : Set (Fin n)) = S} := by
    have hpre := hleft.preimage hassoc
    simpa using hpre
  have hsrc : MeasurableSet[MeasurableSpace.comap source inferInstance]
      {ω | (lisIndexChoiceFinset (fun i =>
        (U ω i, excPsi (e ω) (s ω) (U ω i))) : Set (Fin n)) = S} := by
    refine ⟨{q | (lisIndexChoiceFinset (fun i =>
      (q.2.2 i, excPsi (⇑q.1) q.2.1 (q.2.2 i))) : Set (Fin n)) = S}, hright, ?_⟩
    ext ω
    rfl
  have hcomap := comap_excursionSignFin_right_eq_raw e s U
  change MeasurableSet[MeasurableSpace.comap raw inferInstance] _
  rw [← hcomap]
  exact hsrc

/-- Distinct iid sample indices have distinct second coordinates almost surely, after averaging
over the excursion/sign state. -/
theorem ae_sampled_excPsi_pair_ne_of_measurable_signs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : ℕ → Ω → I) (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs_meas : Measurable s)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t), s ω)) (fun ω i => U i ω) P) :
    ∀ᵐ ω ∂P, excPsi (e ω) (s ω) (U i ω) ≠ excPsi (e ω) (s ω) (U j ω) := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let V : Ω → (ℕ → I) := fun ω i => U i ω
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have heC : Measurable e := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hX : Measurable X := heC.prodMk hs_meas
  have hV : AEMeasurable V P := hU.aemeasurable
  have hind : IndepFun X V P := indepFun_continuousState_of_raw e s U hU_ind
  have hId : HasLaw (fun v : ℕ → I => fun k : ℕ => v k) Pi Pi := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    exact Measure.map_id
  have hset : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) |
      excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) ≠
        excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ))} := by
    have hi : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) =>
        excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) :=
      LISPowerLaw.Setup.measurable_excPsi_joint.comp
        (measurable_fst.prodMk ((measurable_pi_apply (i : ℕ)).comp measurable_snd))
    have hj : Measurable fun q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) =>
        excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ)) :=
      LISPowerLaw.Setup.measurable_excPsi_joint.comp
        (measurable_fst.prodMk ((measurable_pi_apply (j : ℕ)).comp measurable_snd))
    exact (measurableSet_eq_fun hi hj).compl
  have hperm := ae_sepPermuton_isPermuton e s he_meas he
  have hfiber : ∀ᵐ ω ∂P, ∀ᵐ u ∂Pi,
      excPsi (e ω) (s ω) (u (i : ℕ)) ≠ excPsi (e ω) (s ω) (u (j : ℕ)) := by
    have hijval : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    filter_upwards [hperm] with ω hω
    exact ae_iid_map_coordinates_ne (fun k (u : ℕ → I) => u k) hId
      (excPsi (e ω) (s ω)) (LISPowerLaw.measurable_excPsi _ _)
      (map_excPsi_volume_of_isPermuton hω) hijval
  have htarget : ∀ᵐ q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I)
      ∂(P.map X).prod Pi,
      excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) ≠
        excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ)) := by
    let F : Ω × (ℕ → I) → (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) :=
      Prod.map X id
    have hF : Measurable F := (hX.comp measurable_fst).prodMk measurable_snd
    have hsetΩ : MeasurableSet {q : Ω × (ℕ → I) |
        excPsi (e q.1) (s q.1) (q.2 (i : ℕ)) ≠
          excPsi (e q.1) (s q.1) (q.2 (j : ℕ))} := by
      exact hset.preimage hF
    have hΩ : ∀ᵐ q : Ω × (ℕ → I) ∂P.prod Pi,
        excPsi (e q.1) (s q.1) (q.2 (i : ℕ)) ≠
          excPsi (e q.1) (s q.1) (q.2 (j : ℕ)) :=
      (Measure.ae_prod_iff_ae_ae hsetΩ).2 hfiber
    have hΩzero : (P.prod Pi)
        {q | ¬ (excPsi (e q.1) (s q.1) (q.2 (i : ℕ)) ≠
          excPsi (e q.1) (s q.1) (q.2 (j : ℕ)))} = 0 := (ae_iff).1 hΩ
    have hmap : (P.prod Pi).map F = (P.map X).prod Pi := by
      dsimp [F, Pi]
      rw [← Measure.map_prod_map P (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
        hX measurable_id]
      simp
    have hzero : ((P.map X).prod Pi)
        {q | ¬ (excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) ≠
          excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ)))} = 0 := by
      have hcomp : {q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) |
          ¬ (excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) ≠
            excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ)))} =
          ({q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) |
            excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) ≠
            excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ))}ᶜ) := by
        ext q
        rfl
      rw [← hmap]
      rw [hcomp, Measure.map_apply hF hset.compl]
      have hpre : F ⁻¹' {q : (C(I, ℝ) × (ℕ → Sign)) × (ℕ → I) |
          excPsi (⇑q.1.1) q.1.2 (q.2 (i : ℕ)) ≠
            excPsi (⇑q.1.1) q.1.2 (q.2 (j : ℕ))}ᶜ =
          {q : Ω × (ℕ → I) | excPsi (e q.1) (s q.1) (q.2 (i : ℕ)) =
            excPsi (e q.1) (s q.1) (q.2 (j : ℕ))} := by
        ext q
        simp [F, X]
      rw [hpre]
      simpa only [ne_eq, not_not] using hΩzero
    exact ae_iff.mpr hzero
  have hprod := (Measure.ae_prod_iff_ae_ae hset).1 htarget
  have hprod' : ∀ᵐ y : C(I, ℝ) × (ℕ → Sign) ∂(P.map X),
      ∀ᵐ u : ℕ → I ∂(P.map V),
      excPsi (⇑y.1) y.2 (u (i : ℕ)) ≠ excPsi (⇑y.1) y.2 (u (j : ℕ)) := by
    rw [hU.map_eq]
    exact hprod
  have hresult := LISPowerLaw.Proofs.Lemma22.ae_pair_of_indep_of_ae_product
    X V hX.aemeasurable hV hind (fun y u =>
      excPsi (⇑y.1) y.2 (u (i : ℕ)) ≠ excPsi (⇑y.1) y.2 (u (j : ℕ))) hset hprod'
  simpa [X, V] using hresult

/-- The sampled excursion-coordinate map is injective almost surely. -/
theorem ae_sampled_excPsi_injective_of_measurable_signs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : ℕ → Ω → I) (n : ℕ)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs_meas : Measurable s)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t), s ω)) (fun ω i => U i ω) P) :
    ∀ᵐ ω ∂P, Function.Injective fun i : Fin n => excPsi (e ω) (s ω) (U i ω) := by
  change ∀ᵐ ω ∂P, ∀ i j : Fin n,
    excPsi (e ω) (s ω) (U i ω) = excPsi (e ω) (s ω) (U j ω) → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have hne := ae_sampled_excPsi_pair_ne_of_measurable_signs e s U n hij
      he_meas he hs_meas hU hU_ind
    filter_upwards [hne] with ω hω
    intro heq
    exact (hω heq).elim

/-- The sampled excursion-coordinate map is injective under the packet's almost-everywhere
measurability hypothesis on the sign sequence. -/
theorem ae_sampled_excPsi_injective_of_sign_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : ℕ → Ω → I) (n : ℕ) (p : I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t), s ω)) (fun ω i => U i ω) P) :
    ∀ᵐ ω ∂P, Function.Injective fun i : Fin n => excPsi (e ω) (s ω) (U i ω) := by
  let s' : Ω → ℕ → Sign := hs.aemeasurable.mk s
  have hs'_meas : Measurable s' := hs.aemeasurable.measurable_mk
  have hs_eq : s =ᵐ[P] s' := hs.aemeasurable.ae_eq_mk
  have hstate_eq : (fun ω => ((fun t => e ω t), s ω)) =ᵐ[P]
      (fun ω => ((fun t => e ω t), s' ω)) := by
    filter_upwards [hs_eq] with ω hω
    simp [hω]
  have hind' : IndepFun (fun ω => ((fun t => e ω t), s' ω))
      (fun ω i => U i ω) P := by
    exact hU_ind.congr'
      (Filter.Eventually.of_forall fun _ => hstate_eq)
      (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl)
  have hmain := ae_sampled_excPsi_injective_of_measurable_signs
    e s' U n he_meas he hs'_meas hU hind'
  filter_upwards [hmain, hs_eq] with ω hω hsω
  simpa [s', hsω] using hω

/-- Step 1: choose a longest increasing subsequence measurably from the path, signs, and
uniform sample, and verify its order and cardinality almost surely. -/
theorem step1_lis_index_choice (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t), s ω)) (fun ω i => U i ω) P) :
    ∃ K : (n : ℕ) → Ω → Set (Fin n),
      (∀ (n : ℕ) (S : Set (Fin n)), MeasurableSet[MeasurableSpace.comap
        (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U i ω)) inferInstance]
        {ω | K n ω = S}) ∧
      ∀ n : ℕ, ∀ᵐ ω ∂P,
        (∀ i ∈ K n ω, ∀ j ∈ K n ω, U i ω < U j ω →
          excPsi (e ω) (s ω) (U i ω) < excPsi (e ω) (s ω) (U j ω)) ∧
        Set.ncard (K n ω) =
          permLIS (inducedPerm fun i : Fin n =>
            (U i ω, excPsi (e ω) (s ω) (U i ω))) := by
  let K : (n : ℕ) → Ω → Set (Fin n) := fun n ω =>
    (lisIndexChoiceFinset (fun i : Fin n =>
      (U i ω, excPsi (e ω) (s ω) (U i ω))) : Set (Fin n))
  refine ⟨K, ?_, ?_⟩
  · intro n S
    simpa [K] using measurable_lisIndexChoiceSet_comap_raw_right e s
      (fun (ω : Ω) (i : Fin n) => U i ω) S
  · intro n
    let Z : Ω → Fin n → I × I := fun ω i =>
      (U i ω, excPsi (e ω) (s ω) (U i ω))
    have hx := ae_injective_uniformFinSample U hU n
    have hy := ae_sampled_excPsi_injective_of_sign_law e s U n p he_meas he hs hU hU_ind
    have hcorrect := ae_lisIndexChoiceSet_correct_of_coordinate_injective Z hx hy
    simpa [K, Z] using hcorrect

end LISPowerLaw.Proofs.LawTransfer

end
