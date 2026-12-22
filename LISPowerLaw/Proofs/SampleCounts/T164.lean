module

public import LISPowerLaw.Proofs.SampleCounts.CountIdentities
public import LISPowerLaw.Proofs.CellMeasurability.HittingGate
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.LawTransfer.LISChoice
public import LISPowerLaw.Proofs.LowerBoundCells.T162

/-! Occupancy estimate for the hitting cells. -/

@[expose] public section

namespace LISPowerLaw.Proofs.SampleCounts

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private theorem indepFun_prod_factor {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hz : AEMeasurable z P)
    (hX : IndepFun x (fun ω => (y ω, z ω)) P) (hYZ : IndepFun y z P) :
    IndepFun (fun ω => (x ω, y ω)) z P := by
  let μX := P.map x
  let μY := P.map y
  let μZ := P.map z
  have hmapXPair : P.map (fun ω => (x ω, (y ω, z ω))) = μX.prod (μY.prod μZ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hx (hy.prodMk hz)] at hX
    rw [hX, (indepFun_iff_map_prod_eq_prod_map_map hy hz).1 hYZ]
  have hmapTriple : P.map (fun ω => ((x ω, y ω), z ω)) = (μX.prod μY).prod μZ := by
    calc
      P.map (fun ω => ((x ω, y ω), z ω)) =
          Measure.map MeasurableEquiv.prodAssoc.symm
            (P.map (fun ω => (x ω, (y ω, z ω)))) := by
        have hfun : (fun ω => ((x ω, y ω), z ω)) =
            MeasurableEquiv.prodAssoc.symm ∘ (fun ω => (x ω, (y ω, z ω))) := by
          funext ω
          rfl
        rw [hfun]
        rw [← MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable.map_map_of_aemeasurable
          (hx.prodMk (hy.prodMk hz))]
      _ = Measure.map MeasurableEquiv.prodAssoc.symm (μX.prod (μY.prod μZ)) := by
        rw [hmapXPair]
      _ = (μX.prod μY).prod μZ := by
        have hassoc : Measure.map MeasurableEquiv.prodAssoc ((μX.prod μY).prod μZ) =
            μX.prod (μY.prod μZ) := Measure.prodAssoc_prod
        rw [← hassoc, MeasurableEquiv.map_symm_map]
  have hmapXY : P.map (fun ω => (x ω, y ω)) = μX.prod μY := by
    have hproj : P.map (fun ω => (x ω, y ω)) =
        Measure.map Prod.fst (P.map (fun ω => ((x ω, y ω), z ω))) := by
      have hfun : (fun ω => (x ω, y ω)) =
          Prod.fst ∘ (fun ω => ((x ω, y ω), z ω)) := by
        funext ω
        rfl
      rw [hfun]
      rw [← measurable_fst.aemeasurable.map_map_of_aemeasurable
        ((hx.prodMk hy).prodMk hz)]
    rw [hproj, hmapTriple, Measure.map_fst_prod, measure_univ, one_smul]
  apply (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2
  rw [hmapTriple, hmapXY]

/-- Reindexing the coordinates other than `i` preserves the iid uniform law, and separates
that sequence from coordinate `i`. -/
theorem iid_uniform_complement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (V : ℕ → Ω → I)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P) (i : ℕ) :
    HasLaw (fun ω j => V (if j < i then j else j + 1) ω)
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
      IndepFun (fun ω => V i ω)
        (fun ω j => V (if j < i then j else j + 1) ω) P := by
  let skipIndex : ℕ → ℕ := fun j => if j < i then j else j + 1
  let rest : (ℕ → I) → ℕ → I := fun v j => v (skipIndex j)
  let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have hskipIndex_inj : Function.Injective skipIndex := by
    intro j k h
    simp only [skipIndex] at h
    split_ifs at h <;> omega
  have hrestMeas : Measurable rest := by
    exact measurable_pi_iff.2 fun j => measurable_pi_apply (skipIndex j)
  have hrestLawPi : HasLaw rest Pi Pi := by
    refine ⟨hrestMeas.aemeasurable, ?_⟩
    simpa only [rest, Pi] using
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ => (volume : Measure I)) hskipIndex_inj)
  have hrestLaw : HasLaw (fun ω j => V (skipIndex j) ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P := by
    exact hrestLawPi.comp hV
  have hheadLawPi : HasLaw (fun v : ℕ → I => v i) (volume : Measure I) Pi := by
    exact ⟨(measurable_pi_apply i).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i⟩
  have hheadLaw : HasLaw (fun ω => V i ω) (volume : Measure I) P := hheadLawPi.comp hV
  have hcoordInd : iIndepFun (fun j (v : ℕ → I) => v j) Pi :=
    iIndepFun_infinitePi (X := fun _ (x : I) => x) (by fun_prop)
  let S : Set ℕ := {i}
  let T : Set ℕ := Set.range skipIndex
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro j hj ⟨k, rfl⟩
    simp only [S, Set.mem_singleton_iff] at hj
    by_cases hki : k < i
    · simp [skipIndex, hki] at hj
      omega
    · simp [skipIndex, hki] at hj
      omega
  let headMap : (S → I) → I := fun f => f ⟨i, Set.mem_singleton i⟩
  let tailMap : (T → I) → ℕ → I := fun f j => f ⟨skipIndex j, ⟨j, rfl⟩⟩
  have hSetInd := hcoordInd.indepFun_set S T hST
    (fun j => measurable_pi_apply (j : ℕ))
  have hheadMapMeas : Measurable headMap := measurable_pi_apply _
  have htailMapMeas : Measurable tailMap := measurable_pi_iff.2 fun j =>
    measurable_pi_apply (⟨skipIndex j, ⟨j, rfl⟩⟩ : T)
  have hPiInd : IndepFun (fun v : ℕ → I => v i) rest Pi := by
    have hheadFun : (fun v : ℕ → I => v i) =
        headMap ∘ (fun v (j : S) => v j) := by
      funext v
      rfl
    have htailFun : rest = tailMap ∘ (fun v (j : T) => v j) := by
      funext v j
      rfl
    rw [hheadFun, htailFun]
    exact hSetInd.comp hheadMapMeas htailMapMeas
  have hpairLawPi : HasLaw (fun v : ℕ → I => (v i, rest v))
      ((volume : Measure I).prod Pi) Pi := hPiInd.hasLaw_prod hheadLawPi hrestLawPi
  have hpairLaw : HasLaw (fun ω => (V i ω, fun j => V (skipIndex j) ω))
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) P := by
    convert hpairLawPi.comp hV using 1
    rfl
  have hheadAEM : AEMeasurable (fun ω => V i ω) P := hV.aemeasurable.eval i
  have htailAEM : AEMeasurable (fun ω j => V (skipIndex j) ω) P := hrestLaw.aemeasurable
  have hind : IndepFun (fun ω => V i ω) (fun ω j => V (skipIndex j) ω) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hheadAEM htailAEM).2
    rw [hpairLaw.map_eq, hheadLaw.map_eq, hrestLaw.map_eq]
  exact ⟨hrestLaw, hind⟩

/-- The samples away from a fixed center remain independent of the excursion, signs, and
center-point data. -/
theorem iid_uniform_complement_indep_state_center {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : AEMeasurable s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P) (i : ℕ) :
    HasLaw (fun ω j => V (if j < i then j else j + 1) ω)
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
      IndepFun (fun ω => ((e ω, s ω), V i ω))
        (fun ω j => V (if j < i then j else j + 1) ω) P := by
  let Z : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let rest : Ω → ℕ → I := fun ω j => V (if j < i then j else j + 1) ω
  let split : (ℕ → I) → I × (ℕ → I) := fun v =>
    (v i, fun j => v (if j < i then j else j + 1))
  have heC : Measurable e := Regularity.measurable_continuous_sample he_meas
  have hZ : AEMeasurable Z P := heC.aemeasurable.prodMk hs
  have hhead : AEMeasurable (fun ω => V i ω) P := hV.aemeasurable.eval i
  have hrest : AEMeasurable rest P :=
    (iid_uniform_complement V hV i).1.aemeasurable
  have hsplitMeas : Measurable split := by
    exact (measurable_pi_apply i).prodMk
      (measurable_pi_iff.2 fun j => measurable_pi_apply (if j < i then j else j + 1))
  have hstateRaw : IndepFun Z (fun ω => (V i ω, rest ω)) P := by
    have hraw : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
        (fun ω => (V i ω, rest ω)) P := by
      exact hVind.comp measurable_id hsplitMeas
    have hstate : IndepFun Z (fun ω => (V i ω, rest ω)) P := by
      change Indep
        ((inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap Z)
        ((inferInstance : MeasurableSpace (I × (ℕ → I))).comap
          (fun ω => (V i ω, rest ω))) P
      rw [LawTransfer.comap_excursionSign_eq_raw]
      exact hraw
    exact hstate
  have hcenterRest := (iid_uniform_complement V hV i).2
  have hfactor := indepFun_prod_factor Z (fun ω => V i ω) rest
    hZ hhead hrest hstateRaw hcenterRest
  exact ⟨(iid_uniform_complement V hV i).1, hfactor⟩

/-- Enumerate the naturals after deleting the index `i`. -/
private def skipNatural (i j : ℕ) : ℕ := if j < i then j else j + 1

/-- The predecessor in the sequence obtained by deleting `i` from the naturals. -/
private def previousFinIndex {n : ℕ} (i j : Fin n) (hji : j ≠ i) : Fin n :=
  if j.val < i.val then j else ⟨j.val - 1, by
    have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
    omega⟩

private theorem skipNatural_previousFinIndex {n : ℕ} (i j : Fin n) (hji : j ≠ i) :
    skipNatural i.val (previousFinIndex i j hji).val = j.val := by
  by_cases h : j.val < i.val
  · simp [skipNatural, previousFinIndex, h]
  · have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
    have hij : i.val < j.val := by omega
    have hprev : (previousFinIndex i j hji).val = j.val - 1 := by
      simp [previousFinIndex, h]
    have hprevsmall : ¬(j.val - 1 < i.val) := by omega
    simp [skipNatural, hprev, hprevsmall]
    omega

/-- Removing one designated index from a finite sample changes its occupancy by at most one
when the remaining indices are enumerated in order by `skipIndex`. -/
private theorem ncard_filter_le_one_add_reindexed {n : ℕ} (i : Fin n)
    (A B : Fin n → Prop) [DecidablePred A] [DecidablePred B]
    (hAB : ∀ j : Fin n, A j → ∀ hji : j ≠ i,
      B (previousFinIndex i j hji)) :
    (Set.ncard {j : Fin n | A j} : ℕ) ≤
      (Set.ncard {j : Fin n | B j} : ℕ) + 1 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter A
  let T : Finset (Fin n) := Finset.univ.filter B
  let down : (j : Fin n) → j ≠ i → Fin n := previousFinIndex i
  let f : Fin n → Fin n := fun j => if hji : j ≠ i then down j hji else i
  have hmap : Set.MapsTo f ((S.erase i : Finset (Fin n)) : Set (Fin n)) T := by
    intro j hj
    change j ∈ S.erase i at hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
    have hAj : A j := (Finset.mem_filter.mp hjS).2
    have hB : B (f j) := by
      simpa [f, hji] using hAB j hAj hji
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
  have hinj : Set.InjOn f ((S.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro j hj k hk hfk
    have hjne : j ≠ i := by
      change j ∈ S.erase i at hj
      exact (Finset.mem_erase.mp hj).1
    have hkne : k ≠ i := by
      change k ∈ S.erase i at hk
      exact (Finset.mem_erase.mp hk).1
    have hfk' : down j hjne = down k hkne := by
      simpa [f, hjne, hkne] using hfk
    have hvalj : (down j hjne).val = if j.val < i.val then j.val else j.val - 1 := by
      dsimp [down, previousFinIndex]
      split_ifs <;> rfl
    have hvalk : (down k hkne).val = if k.val < i.val then k.val else k.val - 1 := by
      dsimp [down, previousFinIndex]
      split_ifs <;> rfl
    have hval := congrArg Fin.val hfk'
    rw [hvalj, hvalk] at hval
    by_cases hji' : j.val < i.val <;> by_cases hki' : k.val < i.val <;>
      simp [hji', hki'] at hval <;> omega
  have hcard : (S.erase i).card ≤ T.card :=
    Finset.card_le_card_of_injOn f hmap hinj
  have hcardS : S.card ≤ (S.erase i).card + 1 := by
    by_cases hi : i ∈ S
    · rw [Finset.card_erase_add_one hi]
    · rw [Finset.erase_eq_of_notMem hi]
      omega
  have hnat : S.card ≤ T.card + 1 := by omega
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  simpa [S, T] using hnat

/-- A fixed tagged cell has the required binomial upper tail after conditioning on the excursion,
signs, and the sample point that defines its center. -/
private theorem measure_fixed_center_occupancy_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : I) (e : Ω → C(I, ℝ))
    (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P)
    (ζ : ℝ) (n : ℕ) (hn : 0 < n) (i : Fin n) :
    P {ω | (n : ℝ) ^ ζ ≤
      (Set.ncard {j : Fin n | V j ω ∈ taggedCell (e ω) (V i ω)
        (taggedHittingTime (e ω) (V i ω)
          ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩)} : ℝ)} ≤
      ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
  classical
  let ε : Set.Ioi (0 : ℝ) :=
    ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
  let X : Ω → (C(I, ℝ) × (ℕ → Sign)) × I := fun ω => ((e ω, s ω), V i ω)
  let W : ℕ → Ω → I := fun j ω => V (skipNatural i.val j) ω
  obtain ⟨Araw, hAraw, htrace⟩ := CellMeasurability.hittingCell_measurableSet ε
  let raw : ((C(I, ℝ) × (ℕ → Sign)) × I) × I → (I → ℝ) × I × I :=
    fun z => ((z.1.1.1 : I → ℝ), (z.1.2, z.2))
  let A : Set (((C(I, ℝ) × (ℕ → Sign)) × I) × I) := raw ⁻¹' Araw
  have hcoe : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
    exact measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hraw : Measurable raw := by
    have hpath : Measurable (fun z : ((C(I, ℝ) × (ℕ → Sign)) × I) × I =>
        (z.1.1.1 : I → ℝ)) := by measurability
    have hcenter : Measurable (fun z : ((C(I, ℝ) × (ℕ → Sign)) × I) × I => z.1.2) :=
      by measurability
    exact hpath.prodMk (hcenter.prodMk measurable_snd)
  have hA : MeasurableSet A := hAraw.preimage hraw
  have hXmeasPath : Measurable e := Regularity.measurable_continuous_sample he_meas
  have hX : AEMeasurable X P := by
    exact (hXmeasPath.aemeasurable.prodMk hs.aemeasurable).prodMk
      (hV.aemeasurable.eval (i : ℕ))
  have hcomp := iid_uniform_complement_indep_state_center e s V he_meas hs.aemeasurable hV hVind i.val
  have hW : HasLaw (fun ω j => W j ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P := by
    simpa [W, skipNatural] using hcomp.1
  have hXW : IndepFun X (fun ω j => W j ω) P := by
    simpa [X, W, skipNatural] using hcomp.2
  have hq : ∀ᵐ ω ∂P,
      (volume {t : I | (X ω, t) ∈ A}).toReal ≤ (1 / (n : ℝ)) := by
    filter_upwards with ω
    have hset : {t : I | (X ω, t) ∈ A} =
        taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε) := by
      ext t
      change ((e ω : I → ℝ), (V i ω, t)) ∈ Araw ↔ _
      exact htrace (e ω) (V i ω) t
    rw [hset]
    have hlen := FragmentCells.taggedFragmentLength_taggedHittingTime_le (e ω) (V i ω) ε
    simpa [ε, taggedFragmentLength] using hlen
  have hCountCompare : ∀ ω, (Set.ncard {j : Fin n | V j.1 ω ∈
      taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε)} : ℕ) ≤
      (Set.ncard {j : Fin n | (X ω, W j.1 ω) ∈ A} : ℕ) + 1 := by
    intro ω
    exact ncard_filter_le_one_add_reindexed i
      (fun j => V j.1 ω ∈ taggedCell (e ω) (V i ω)
        (taggedHittingTime (e ω) (V i ω) ε))
      (fun j => (X ω, W j.1 ω) ∈ A) (by
        intro j hj hji
        have hidx := skipNatural_previousFinIndex i j hji
        change raw (X ω, V (skipNatural i.val (previousFinIndex i j hji).val) ω) ∈ Araw
        rw [hidx]
        simpa [raw, X] using (htrace (e ω) (V i ω) (V j.1 ω)).mpr hj)
  have hTail := measure_count_ge_le X W hX hW hXW A hA
    (1 / (n : ℝ)) hq n ((n : ℝ) ^ ζ - 1)
  let bad : Set Ω := {ω | (n : ℝ) ^ ζ ≤
    (Set.ncard {j : Fin n | V j.1 ω ∈ taggedCell (e ω) (V i ω)
      (taggedHittingTime (e ω) (V i ω) ε)} : ℝ)}
  let tail : Set Ω := {ω | (n : ℝ) ^ ζ - 1 ≤
    (Set.ncard {j : Fin n | (X ω, W j.1 ω) ∈ A} : ℝ)}
  have hsub : bad ⊆ tail := by
    intro ω hω
    have hle := hCountCompare ω
    have hcast : ((Set.ncard {j : Fin n | V j.1 ω ∈ taggedCell (e ω) (V i ω)
        (taggedHittingTime (e ω) (V i ω) ε)} : ℕ) : ℝ) ≤
        ((Set.ncard {j : Fin n | (X ω, W j.1 ω) ∈ A} : ℕ) : ℝ) + 1 := by
      exact_mod_cast hle
    change (n : ℝ) ^ ζ ≤ _ at hω
    change (n : ℝ) ^ ζ - 1 ≤ _
    linarith
  have hscalar : Real.exp (-( (n : ℝ) ^ ζ - 1)) *
      Real.exp ((Real.exp 1 - 1) * (n : ℝ) * (1 / (n : ℝ))) =
      Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ)) := by
    rw [show (Real.exp 1 - 1) * (n : ℝ) * (1 / (n : ℝ)) = Real.exp 1 - 1 by
      field_simp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    P bad ≤ P tail := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) ^ ζ - 1)) *
        Real.exp ((Real.exp 1 - 1) * n * (1 / (n : ℝ)))) := by
      simpa [tail] using hTail
    _ = ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
      rw [hscalar]
/-- Proof plan: for each center index, package the excursion, signs, and center point as the
conditioning variable, reindex the remaining iid uniform samples as a fresh sequence, and apply
`measure_count_ge_le` to the measurable hitting cell. The cell volume is at most `1/n`; a union
bound over the centers gives the claimed exponential estimate. -/
theorem clm2_occupancy_bound (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (_he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (_hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P)
    (ζ : ℝ) (_hζ : 0 < ζ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ) (hn : 0 < n),
      P {ω | ∃ i : Fin n, (n : ℝ) ^ ζ ≤ (Set.ncard {j : Fin n | V j ω ∈ taggedCell (e ω) (V i ω)
          (taggedHittingTime (e ω) (V i ω)
            ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩)} : ℝ)} ≤
        ENNReal.ofReal (c₁ * (n : ℝ) * Real.exp (-c₂ * (n : ℝ) ^ ζ)) := by
  refine ⟨Real.exp (Real.exp 1), 1, Real.exp_pos _, one_pos, ?_⟩
  intro n hn
  let bad : Fin n → Set Ω := fun i =>
    {ω | (n : ℝ) ^ ζ ≤ (Set.ncard {j : Fin n | V j ω ∈ taggedCell (e ω) (V i ω)
      (taggedHittingTime (e ω) (V i ω)
        ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩)} : ℝ)}
  have hcover : {ω | ∃ i : Fin n, ω ∈ bad i} = ⋃ i ∈ Finset.univ, bad i := by
    ext ω
    simp [bad]
  have hfinite := measure_biUnion_finset_le (μ := P) Finset.univ bad
  have hcell : ∀ i : Fin n, P (bad i) ≤
      ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
    intro i
    simpa [bad] using
      measure_fixed_center_occupancy_tail p e s V he_meas hs hV hVind ζ n hn i
  have hsum : (∑ i ∈ Finset.univ, P (bad i)) ≤
      (n : ℕ) • ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
    calc
      (∑ i ∈ Finset.univ, P (bad i)) ≤
          ∑ i ∈ Finset.univ,
            ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hcell i
      _ = _ := by simp
  calc
    P {ω | ∃ i : Fin n, (n : ℝ) ^ ζ ≤ (Set.ncard {j : Fin n | V j ω ∈ taggedCell (e ω) (V i ω)
        (taggedHittingTime (e ω) (V i ω)
          ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩)} : ℝ)}
        = P (⋃ i ∈ Finset.univ, bad i) := by
          congr 1
    _ ≤ ∑ i ∈ Finset.univ, P (bad i) := hfinite
    _ ≤ (n : ℕ) • ENNReal.ofReal
        (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := hsum
    _ = ENNReal.ofReal
        (Real.exp (Real.exp 1) * (n : ℝ) * Real.exp (-((n : ℝ) ^ ζ))) := by
          rw [← ENNReal.ofReal_nsmul]
          congr 1
          simp [nsmul_eq_mul, mul_left_comm, mul_comm]
    _ = ENNReal.ofReal
        (Real.exp (Real.exp 1) * (n : ℝ) * Real.exp (-(1 : ℝ) * (n : ℝ) ^ ζ)) := by
          congr 1
          congr 2
          ring

end LISPowerLaw.Proofs.SampleCounts

end
