module

public import LISPowerLaw.Frozen.D106_NotDiscardedUpTo
public import LISPowerLaw.Frozen.D108_discardRuleOf
public import LISPowerLaw.Proofs.CellMeasurability.BalancedHeight
public import LISPowerLaw.Proofs.CellMeasurability.DiscardRule
public import LISPowerLaw.Proofs.Regularity.Measurability

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

private def notDiscardedCandidate (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ)
    (n : ℕ) (S : Set (Fin n)) (j : ℕ)
    (z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I) : Prop := by
  let m := ratMinSelector j z.1
  exact ¬ (IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 m ∧
      (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 m) ∧
      m ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.minus) ∨
    ¬ (z.2.2.2 ∈ splitCellCore z.1 m) ∨
    ¬ (((z.1 m : ℝ) : EReal) ≤ nthBalancedNegHeight z.1 z.2.1 r z.2.2.2 k) ∨
    z.2.2.2 ∉ discardRuleOf z.1 (z.2.2.1 '' S) m

private theorem measurableSet_notDiscardedCandidate (r : Set.Ioo (1 / 2 : ℝ) 1)
    (k n : ℕ) (S : Set (Fin n)) (j : ℕ) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      notDiscardedCandidate r k n S j z} := by
  let m : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I → I :=
    fun z => ratMinSelector j z.1
  have hm : Measurable m := (measurable_ratMinSelector j).comp measurable_fst
  let V : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I →
      C(I, ℝ) × (Fin n → I) × I × I := fun z => (z.1, z.2.2.1, m z, z.2.2.2)
  have hV : Measurable V := by
    exact measurable_fst.prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (hm.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hdiscard : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      z.2.2.2 ∈ discardRuleOf z.1 (z.2.2.1 '' S) (m z)} :=
    measurableSet_mem_discardRuleOf n S |>.preimage hV
  have hcore : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      z.2.2.2 ∈ splitCellCore z.1 (m z)} := by
    exact measurableSet_mem_splitCellCore.preimage
      (measurable_fst.prodMk (hm.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hbase : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z) ∧
      (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)) ∧
      m z ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.minus} := by
    have hU : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
        IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z)} := by
      exact measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk hm)
    have hleast : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
        ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} := by
      have ht (i : ℕ) : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
          ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} :=
        (measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk hm)).compl
      rw [show {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
          ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} =
          ⋂ i : ℕ, if i < j then {z | ¬ IsUniqueMinOn z.1
            (ratInterval i).1 (ratInterval i).2 (m z)} else Set.univ by
              ext z
              simp [Set.mem_iInter]]
      exact MeasurableSet.iInter fun i => by split_ifs <;> simp [ht]
    have hmI : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
        m z ∈ Set.Ioo (0 : I) 1} := measurableSet_Ioo.preimage hm
    have hsign : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
        z.2.1 j = Sign.minus} := by
      exact (measurableSet_singleton Sign.minus).preimage
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    exact hU.inter (hleast.inter (hmI.inter hsign))
  have heval : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I => z.1 (m z) := by
    exact continuous_eval.measurable.comp (measurable_fst.prodMk hm)
  have hheight : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      (((z.1 (m z) : ℝ) : EReal) ≤ nthBalancedNegHeight z.1 z.2.1 r z.2.2.2 k)} := by
    have hleft : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I =>
        ((z.1 (m z) : ℝ) : EReal) := measurable_coe_real_ereal.comp heval
    have hright : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I =>
        nthBalancedNegHeight z.1 z.2.1 r z.2.2.2 k := by
      have hψ : Measurable (fun w : C(I, ℝ) × (ℕ → Sign) × I =>
          nthBalancedNegHeight w.1 w.2.1 r w.2.2 k) := measurable_nthBalancedNegHeight r k
      have harg : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I =>
          (z.1, z.2.1, z.2.2.2) := by
        exact measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have heq : (fun z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I =>
          nthBalancedNegHeight z.1 z.2.1 r z.2.2.2 k) =
          (fun z => (fun w : C(I, ℝ) × (ℕ → Sign) × I =>
            nthBalancedNegHeight w.1 w.2.1 r w.2.2 k)
              (z.1, z.2.1, z.2.2.2)) := by
        funext z
        rfl
      rw [heq]
      exact hψ.comp harg
    exact measurableSet_le hleft hright
  unfold notDiscardedCandidate
  exact hbase.compl.union (hcore.compl.union (hheight.compl.union hdiscard.compl))

theorem measurableSet_notDiscardedUpTo_discardRuleOf
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k n : ℕ) (S : Set (Fin n)) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      NotDiscardedUpTo z.1 z.2.1 (discardRuleOf z.1 (z.2.2.1 '' S)) r z.2.2.2 k} := by
  let Cnd : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I → Prop := fun z =>
    ∀ j, notDiscardedCandidate r k n S j z
  have heq : {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I |
      NotDiscardedUpTo z.1 z.2.1 (discardRuleOf z.1 (z.2.2.1 '' S)) r z.2.2.2 k} =
      {z | Cnd z} := by
    ext z
    constructor
    · intro hND j
      by_cases hb : IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2
          (ratMinSelector j z.1) ∧
          (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2
            (ratMinSelector j z.1)) ∧
          ratMinSelector j z.1 ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.minus
      · right
        by_cases hc : z.2.2.2 ∈ splitCellCore z.1 (ratMinSelector j z.1)
        · right
          by_cases hh : (((z.1 (ratMinSelector j z.1) : ℝ) : EReal) ≤
              nthBalancedNegHeight z.1 z.2.1 r z.2.2.2 k)
          · right
            let m := ratMinSelector j z.1
            have hm : m ∈ Set.Ioo (0 : I) 1 := hb.2.2.1
            have hsg : MinSign z.1 z.2.1 m Sign.minus := ⟨j, hb.1, hb.2.1, hb.2.2.2⟩
            have hw := minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsg
            have hsplit : splitCell z.1 m (minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsg) =
                splitCellCore z.1 m := splitCell_eq_core hw
            have hmem : z.2.2.2 ∈ splitCell z.1 m
                (minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsg) := by
              rw [hsplit]
              exact hc
            have hnot := hND m hm hsg hmem hh
            simpa [notDiscardedCandidate, hb, hc, hh, m] using hnot
          · exact Or.inl hh
        · exact Or.inl hc
      · exact Or.inl hb
    · intro hC m hm hsg hsplit hbound
      rcases hsg with ⟨j, hj, hleast, hsign⟩
      let hsgMin : MinSign z.1 z.2.1 m Sign.minus := ⟨j, hj, hleast, hsign⟩
      let M := ratMinSelector j z.1
      have hM : M = m := (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 z.1 m hj
      have hCand := hC j
      have hbase : IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 M ∧
          (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 M) ∧
          M ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.minus := by
        refine ⟨?_, ?_, ?_, hsign⟩
        · simpa [M, hM] using hj
        · intro i hij hi
          apply hleast i hij
          simpa [M, hM] using hi
        · simpa [M, hM] using hm
      have hw := minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsgMin
      have hsplitEq : splitCell z.1 m
          (minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsgMin) =
          splitCellCore z.1 m := splitCell_eq_core hw
      have hcore : z.2.2.2 ∈ splitCellCore z.1 M := by
        simpa [M, hM] using (hsplitEq ▸ hsplit)
      have hheight : (((z.1 M : ℝ) : EReal) ≤
          nthBalancedNegHeight z.1 z.2.1 r z.2.2.2 k) := by
        simpa [M, hM] using hbound
      have hnot : z.2.2.2 ∉ discardRuleOf z.1 (z.2.2.1 '' S) M := by
        rcases hCand with hbad | hbad | hbad | hnot
        · exact False.elim (hbad hbase)
        · exact False.elim (hbad hcore)
        · exact False.elim (hbad hheight)
        · exact hnot
      simpa [M, hM] using hnot
  rw [heq]
  rw [show {z : C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I | Cnd z} =
      ⋂ j : ℕ, {z | notDiscardedCandidate r k n S j z} by
        ext z
        simp [Cnd, Set.mem_iInter]]
  exact MeasurableSet.iInter fun j => measurableSet_notDiscardedCandidate r k n S j

set_option linter.style.haveILetI false in
theorem measurableSet_notDiscardedUpTo {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (η : Ω → I → Set I)
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1})
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × I | NotDiscardedUpTo (e q.1) (s q.1) (η q.1) r q.2 k} := by
  let raw : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t => e ω t), s ω)
  letI : MeasurableSpace Ω := MeasurableSpace.comap raw inferInstance
  have hη_meas' := hη_meas
  change MeasurableSet[(MeasurableSpace.comap raw inferInstance).prod inferInstance]
    {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1} at hη_meas'
  have hraw : Measurable raw := comap_measurable raw
  have heval (t : I) : Measurable fun ω => e ω t :=
    (measurable_pi_apply t).comp (measurable_fst.comp hraw)
  have he : Measurable e := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample heval
  have hs : Measurable s := measurable_snd.comp hraw
  let path : Ω × I → C(I, ℝ) := fun q => e q.1
  let signs : Ω × I → ℕ → Sign := fun q => s q.1
  let time : Ω × I → I := fun q => q.2
  have hpath : Measurable path := he.comp measurable_fst
  have hsigns : Measurable signs := hs.comp measurable_fst
  have htime : Measurable time := measurable_snd
  let M (j : ℕ) : Ω × I → I := fun q => ratMinSelector j (e q.1)
  have hM (j : ℕ) : Measurable (M j) := (measurable_ratMinSelector j).comp hpath
  have hηmap (j : ℕ) : Measurable (fun q : Ω × I => (q.1, (M j q, q.2))) := by
    exact measurable_fst.prodMk ((hM j).prodMk htime)
  have hηj (j : ℕ) : MeasurableSet {q : Ω × I | q.2 ∈ η q.1 (M j q)} := by
    let F : Ω × I → Ω × (I × I) := fun q => (q.1, (M j q, q.2))
    have hF : Measurable F := hηmap j
    exact hη_meas'.preimage hF
  let candidate (j : ℕ) (q : Ω × I) : Prop := by
    let m := M j q
    exact ¬ (IsUniqueMinOn (e q.1) (ratInterval j).1 (ratInterval j).2 m ∧
        (∀ i < j, ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 m) ∧
        m ∈ Set.Ioo (0 : I) 1 ∧ s q.1 j = Sign.minus) ∨
      ¬ (q.2 ∈ splitCellCore (e q.1) m) ∨
      ¬ (((e q.1 m : ℝ) : EReal) ≤ nthBalancedNegHeight (e q.1) (s q.1) r q.2 k) ∨
      q.2 ∉ η q.1 m
  have hCand (j : ℕ) : MeasurableSet {q : Ω × I | candidate j q} := by
    let m : Ω × I → I := M j
    have hm := hM j
    have hU : MeasurableSet {q : Ω × I |
        IsUniqueMinOn (e q.1) (ratInterval j).1 (ratInterval j).2 (m q)} := by
      exact measurableSet_uniqueMinOn_joint _ _ |>.preimage (hpath.prodMk hm)
    have hleast : MeasurableSet {q : Ω × I |
        ∀ i < j, ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 (m q)} := by
      have ht (i : ℕ) : MeasurableSet {q : Ω × I |
          ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 (m q)} :=
        (measurableSet_uniqueMinOn_joint _ _ |>.preimage (hpath.prodMk hm)).compl
      rw [show {q : Ω × I | ∀ i < j,
          ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 (m q)} =
          ⋂ i : ℕ, if i < j then {q | ¬ IsUniqueMinOn (e q.1)
            (ratInterval i).1 (ratInterval i).2 (m q)} else Set.univ by
              ext q
              simp [Set.mem_iInter]]
      exact MeasurableSet.iInter fun i => by split_ifs <;> simp [ht]
    have hmI : MeasurableSet {q : Ω × I | m q ∈ Set.Ioo (0 : I) 1} :=
      measurableSet_Ioo.preimage hm
    have hsign : MeasurableSet {q : Ω × I | s q.1 j = Sign.minus} := by
      exact (measurableSet_singleton Sign.minus).preimage
        ((measurable_pi_apply j).comp (hs.comp measurable_fst))
    have hbase : MeasurableSet {q : Ω × I |
        IsUniqueMinOn (e q.1) (ratInterval j).1 (ratInterval j).2 (m q) ∧
        (∀ i < j, ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 (m q)) ∧
        m q ∈ Set.Ioo (0 : I) 1 ∧ s q.1 j = Sign.minus} := hU.inter (hleast.inter (hmI.inter hsign))
    have hcore : MeasurableSet {q : Ω × I | q.2 ∈ splitCellCore (e q.1) (m q)} :=
      measurableSet_mem_splitCellCore.preimage (hpath.prodMk (hm.prodMk htime))
    have hη : MeasurableSet {q : Ω × I | q.2 ∈ η q.1 (m q)} := hηj j
    have heval : Measurable fun q : Ω × I => e q.1 (m q) :=
      continuous_eval.measurable.comp (hpath.prodMk hm)
    have hleft : Measurable fun q : Ω × I => ((e q.1 (m q) : ℝ) : EReal) :=
      measurable_coe_real_ereal.comp heval
    have hψ : Measurable (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
        nthBalancedNegHeight z.1 z.2.1 r z.2.2 k) := measurable_nthBalancedNegHeight r k
    have harg : Measurable fun q : Ω × I => (e q.1, s q.1, q.2) :=
      hpath.prodMk (hsigns.prodMk htime)
    have hright : Measurable (fun q : Ω × I => nthBalancedNegHeight (e q.1) (s q.1) r q.2 k) := by
      have heq : (fun q : Ω × I => nthBalancedNegHeight (e q.1) (s q.1) r q.2 k) =
          (fun q => (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
            nthBalancedNegHeight z.1 z.2.1 r z.2.2 k) (e q.1, s q.1, q.2)) := by
        funext q
        rfl
      rw [heq]
      exact hψ.comp harg
    have hheight : MeasurableSet {q : Ω × I |
        (((e q.1 (m q) : ℝ) : EReal) ≤ nthBalancedNegHeight (e q.1) (s q.1) r q.2 k)} :=
      measurableSet_le hleft hright
    unfold candidate
    exact hbase.compl.union (hcore.compl.union (hheight.compl.union hη.compl))
  have heq : {q : Ω × I | NotDiscardedUpTo (e q.1) (s q.1) (η q.1) r q.2 k} =
      {q | ∀ j, candidate j q} := by
    ext q
    constructor
    · intro hND j
      by_cases hb : IsUniqueMinOn (e q.1) (ratInterval j).1 (ratInterval j).2 (M j q) ∧
          (∀ i < j, ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 (M j q)) ∧
          M j q ∈ Set.Ioo (0 : I) 1 ∧ s q.1 j = Sign.minus
      · right
        by_cases hc : q.2 ∈ splitCellCore (e q.1) (M j q)
        · right
          by_cases hh : (((e q.1 (M j q) : ℝ) : EReal) ≤
              nthBalancedNegHeight (e q.1) (s q.1) r q.2 k)
          · right
            have hm : M j q ∈ Set.Ioo (0 : I) 1 := hb.2.2.1
            have hsg : MinSign (e q.1) (s q.1) (M j q) Sign.minus :=
              ⟨j, hb.1, hb.2.1, hb.2.2.2⟩
            have hw := minSign_splitCellWitness (e q.1) (s q.1) (M j q) Sign.minus hm hsg
            have hsplit : splitCell (e q.1) (M j q)
                (minSign_splitCellWitness (e q.1) (s q.1) (M j q) Sign.minus hm hsg) =
                splitCellCore (e q.1) (M j q) := splitCell_eq_core hw
            have hmem : q.2 ∈ splitCell (e q.1) (M j q)
                (minSign_splitCellWitness (e q.1) (s q.1) (M j q) Sign.minus hm hsg) := by
              rw [hsplit]
              exact hc
            have hnot := hND (M j q) hm hsg hmem hh
            simpa [candidate] using hnot
          · exact Or.inl hh
        · exact Or.inl hc
      · exact Or.inl hb
    · intro hC m hm hsg hsplit hbound
      rcases hsg with ⟨j, hj, hleast, hsign⟩
      let hsg' : MinSign (e q.1) (s q.1) m Sign.minus := ⟨j, hj, hleast, hsign⟩
      have hM : M j q = m := (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 (e q.1) m hj
      have hCand := hC j
      have hbase : IsUniqueMinOn (e q.1) (ratInterval j).1 (ratInterval j).2 (M j q) ∧
          (∀ i < j, ¬ IsUniqueMinOn (e q.1) (ratInterval i).1 (ratInterval i).2 (M j q)) ∧
          M j q ∈ Set.Ioo (0 : I) 1 ∧ s q.1 j = Sign.minus := by
        refine ⟨?_, ?_, ?_, hsign⟩
        · simpa [hM] using hj
        · intro i hij hi
          apply hleast i hij
          simpa [hM] using hi
        · simpa [hM] using hm
      have hw := minSign_splitCellWitness (e q.1) (s q.1) m Sign.minus hm hsg'
      have hsplitEq : splitCell (e q.1) m
          (minSign_splitCellWitness (e q.1) (s q.1) m Sign.minus hm hsg') =
          splitCellCore (e q.1) m := splitCell_eq_core hw
      have hcore : q.2 ∈ splitCellCore (e q.1) (M j q) := by
        simpa [hM] using (hsplitEq ▸ hsplit)
      have hheight : (((e q.1 (M j q) : ℝ) : EReal) ≤
          nthBalancedNegHeight (e q.1) (s q.1) r q.2 k) := by
        simpa [hM] using hbound
      have hnot : q.2 ∉ η q.1 (M j q) := by
        rcases hCand with hbad | hbad | hbad | hnot
        · exact False.elim (hbad hbase)
        · exact False.elim (hbad hcore)
        · exact False.elim (hbad hheight)
        · exact hnot
      simpa [hM] using hnot
  rw [heq]
  rw [show {q : Ω × I | ∀ j, candidate j q} = ⋂ j : ℕ, {q | candidate j q} by
    ext q
    simp [Set.mem_iInter]]
  exact MeasurableSet.iInter fun j => hCand j

end LISPowerLaw.Proofs.CellMeasurability

end

