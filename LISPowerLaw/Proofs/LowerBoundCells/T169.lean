module

public import LISPowerLaw.Proofs.LowerBoundCells.T168
public import LISPowerLaw.Proofs.CellMeasurability.Minima
public import LISPowerLaw.Proofs.CellMeasurability.Lengths
public import LISPowerLaw.Proofs.CellMeasurability.LeftLength
public import LISPowerLaw.Proofs.CellMeasurability.Trace

/-! Measurable index sets for the positive-sign choice gate T169. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.CellMeasurability
open scoped unitInterval ENNReal NNReal

/-- If `A` and `B` are independent, and `C` is independent of their pair, then `B` is
independent of the pair `(A,C)`. -/
theorem indepFun_pair_left_right_of_pair_indep {Ω A B C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P) (hZm : AEMeasurable Z P)
    (hXY : IndepFun X Y P) (hPairZ0 : IndepFun (fun ω => (X ω, Y ω)) Z P) :
    IndepFun (fun ω => (X ω, Z ω)) Y P := by
  let μX := P.map X
  let μY := P.map Y
  let μZ := P.map Z
  let F : (A × B) × C → (A × C) × B := fun v => ((v.1.1, v.2), v.1.2)
  let G : A × (B × C) → A × (C × B) := fun v => (v.1, (v.2.2, v.2.1))
  have hX : HasLaw X μX P := ⟨hXm, rfl⟩
  have hY : HasLaw Y μY P := ⟨hYm, rfl⟩
  have hZ : HasLaw Z μZ P := ⟨hZm, rfl⟩
  have hXYlaw : HasLaw (fun ω => (X ω, Y ω)) (μX.prod μY) P :=
    hXY.hasLaw_prod hX hY
  have hPairZ : HasLaw (fun ω => ((X ω, Y ω), Z ω)) ((μX.prod μY).prod μZ) P :=
    hPairZ0.hasLaw_prod hXYlaw hZ
  have hFmeas : Measurable F := by fun_prop
  have hGmeas : Measurable G := by fun_prop
  have hFmap : Measure.map F ((μX.prod μY).prod μZ) = (μX.prod μZ).prod μY := by
    have hcomp : F = MeasurableEquiv.prodAssoc.symm ∘ G ∘
        MeasurableEquiv.prodAssoc := by
      funext v
      rfl
    have hGmap : Measure.map G (μX.prod (μY.prod μZ)) = μX.prod (μZ.prod μY) := by
      change Measure.map (Prod.map id Prod.swap) (μX.prod (μY.prod μZ)) = _
      rw [← Measure.map_prod_map μX (μY.prod μZ) measurable_id measurable_swap]
      simp [Measure.prod_swap]
    have hfunassoc : MeasurableEquiv.prodAssoc.symm ∘
        (G ∘ MeasurableEquiv.prodAssoc) =
          (MeasurableEquiv.prodAssoc.symm ∘ G) ∘ MeasurableEquiv.prodAssoc := by
      funext v
      rfl
    rw [hcomp]
    rw [hfunassoc]
    calc
      Measure.map ((MeasurableEquiv.prodAssoc.symm ∘ G) ∘
          MeasurableEquiv.prodAssoc) ((μX.prod μY).prod μZ) =
        Measure.map MeasurableEquiv.prodAssoc.symm
          (Measure.map G
            (Measure.map MeasurableEquiv.prodAssoc ((μX.prod μY).prod μZ))) := by
              calc
                Measure.map ((MeasurableEquiv.prodAssoc.symm ∘ G) ∘
                    MeasurableEquiv.prodAssoc) ((μX.prod μY).prod μZ) =
                  Measure.map (MeasurableEquiv.prodAssoc.symm ∘ G)
                    (Measure.map MeasurableEquiv.prodAssoc ((μX.prod μY).prod μZ)) :=
                      (Measure.map_map
                (MeasurableEquiv.prodAssoc.symm.measurable.comp hGmeas)
                MeasurableEquiv.prodAssoc.measurable).symm
                _ = Measure.map MeasurableEquiv.prodAssoc.symm
                    (Measure.map G
                      (Measure.map MeasurableEquiv.prodAssoc ((μX.prod μY).prod μZ))) := by
                        exact (Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
                          hGmeas).symm
      _ = Measure.map MeasurableEquiv.prodAssoc.symm
          (Measure.map G (μX.prod (μY.prod μZ))) := by
            rw [Measure.prodAssoc_prod]
      _ = Measure.map MeasurableEquiv.prodAssoc.symm (μX.prod (μZ.prod μY)) := by
            rw [hGmap]
      _ = (μX.prod μZ).prod μY := by
            rw [← Measure.prodAssoc_prod]
            rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
              MeasurableEquiv.prodAssoc.measurable]
            simp
  have hTarget : HasLaw (fun ω => ((X ω, Z ω), Y ω)) ((μX.prod μZ).prod μY) P := by
    have hFlaw : HasLaw F (Measure.map F ((μX.prod μY).prod μZ))
        ((μX.prod μY).prod μZ) := ⟨hFmeas.aemeasurable, rfl⟩
    have hcomp := hFlaw.comp hPairZ
    rw [hFmap] at hcomp
    convert hcomp using 1
    rfl
  have hXZ : HasLaw (fun ω => (X ω, Z ω)) (μX.prod μZ) P := by
    have hfst : HasLaw Prod.fst (Measure.map Prod.fst ((μX.prod μZ).prod μY))
        ((μX.prod μZ).prod μY) := ⟨measurable_fst.aemeasurable, rfl⟩
    have hcomp := hfst.comp hTarget
    have hyOne : μY Set.univ = 1 := by rw [← hY.map_eq]; simp
    rw [Measure.map_fst_prod, hyOne, one_smul] at hcomp
    exact hcomp
  exact (indepFun_iff_hasLaw_prodMk_prod hXZ hY).2 hTarget

/-- An iid sequence avoids a fixed value somewhere in every infinite deterministic set, provided
that value has probability strictly below one. -/
theorem ae_exists_not_eq_on_infiniteSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (b : α)
    (hb : μ {b} < 1) {J : Set ℕ} (hJ : J.Infinite) :
    ∀ᵐ x : ℕ → α ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∃ j ∈ J, x j ≠ b := by
  classical
  let emb : ℕ ↪ J := hJ.natEmbedding
  let q : ℕ → ℕ := fun n => (emb n).1
  have hq : Function.Injective q := fun i j hij => emb.injective (Subtype.ext hij)
  let ν : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ => μ)
  let A : Set (ℕ → α) := {x | ∀ n, x (q n) = b}
  have hAmeas : MeasurableSet A := by
    have hcoord (n : ℕ) : MeasurableSet {x : ℕ → α | x (q n) = b} := by
      change MeasurableSet ((fun x : ℕ → α => x (q n)) ⁻¹' {b})
      exact (measurable_pi_apply (q n)) (measurableSet_singleton b)
    simpa [A, Set.ofPred_forall] using MeasurableSet.iInter hcoord
  have hmap : ν.map (fun x n => x (q n)) = Measure.infinitePi (fun _ : ℕ => μ) :=
    Measure.map_infinitePi_infinitePi_of_inj hq
  have hAzero : ν A = 0 := by
    by_contra hne
    have hApos : 0 < ν A := pos_iff_ne_zero.mpr hne
    have hEn : ∀ n : ℕ,
        ν {x : ℕ → α | ∀ k < n, x (q k) = b} = (μ {b}) ^ n := by
      intro n
      let B : Set (ℕ → α) := {x | ∀ k < n, x k = b}
      have hBmeas : MeasurableSet B := by
        have hcoord (k : ℕ) : MeasurableSet {x : ℕ → α | x k = b} := by
          change MeasurableSet ((fun x : ℕ → α => x k) ⁻¹' {b})
          exact (measurable_pi_apply k) (measurableSet_singleton b)
        have hB' : B = ⋂ k : ℕ, if k < n then {x : ℕ → α | x k = b} else Set.univ := by
          ext x
          simp [B]
        rw [hB']
        apply MeasurableSet.iInter
        intro k
        by_cases hk : k < n <;> simp [hk, hcoord k]
      have hpre : {x : ℕ → α | ∀ k < n, x (q k) = b} =
          (fun x n => x (q n)) ⁻¹' B := by
        ext x
        simp [B]
      rw [hpre, ← Measure.map_apply (by fun_prop) hBmeas, hmap]
      have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => μ)
        (s := Finset.range n) (t := fun _ => {b}) (by intro k hk; exact measurableSet_singleton b)
      have hB : B = Set.pi (Finset.range n) (fun _ => {b}) := by
        ext x
        simp [B, Set.pi]
      rw [hB, hpi]
      simp
    have hbound : ∀ n : ℕ, ν A ≤ (μ {b}) ^ n := by
      intro n
      calc
        ν A ≤ ν {x : ℕ → α | ∀ k < n, x (q k) = b} :=
          measure_mono (by intro x hx; exact fun k hk => hx k)
        _ = (μ {b}) ^ n := hEn n
    have hpow : Tendsto (fun n : ℕ => (μ {b}) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb
    have hconst : Tendsto (fun _ : ℕ => ν A) atTop (𝓝 (ν A)) := tendsto_const_nhds
    have hle : ν A ≤ 0 := le_of_tendsto_of_tendsto' hconst hpow
      hbound
    exact (not_lt_of_ge hle) hApos
  have hgood : ∀ᵐ x : ℕ → α ∂ν, x ∉ A := by
    rw [ae_iff]
    simp [hAzero]
  filter_upwards [hgood] with x hx
  by_contra hnone
  apply hx
  change ∀ n, x (q n) = b
  intro n
  have hqn : q n ∈ J := (emb n).2
  by_contra heq
  exact hnone ⟨q n, hqn, heq⟩

/-- Having infinitely many true coordinates is a measurable predicate on a Boolean sequence. -/
theorem measurableSet_infiniteTrueSupport :
    MeasurableSet {x : ℕ → Bool | {j | x j = true}.Infinite} := by
  have hinf_iff (S : Set ℕ) : S.Infinite ↔ ∀ n, ∃ j ∈ S, n ≤ j := by
    constructor
    · intro hinf n
      by_contra hnone
      have hbdd : BddAbove S := ⟨n, by
        intro j hj
        have hnot : ¬ n ≤ j := by
          intro h
          exact hnone ⟨j, hj, h⟩
        exact le_of_lt (lt_of_not_ge hnot)⟩
      exact hinf ((Set.finite_iff_bddAbove).2 hbdd)
    · intro hunb
      apply Set.infinite_of_not_bddAbove
      intro hbdd
      obtain ⟨n, hn⟩ := hbdd
      obtain ⟨j, hj, hjn⟩ := hunb (n + 1)
      exact (not_le_of_gt (by omega : n < n + 1)) (le_trans hjn (hn hj))
  have hcoord (j : ℕ) : MeasurableSet {x : ℕ → Bool | x j = true} := by
    change MeasurableSet ((fun x : ℕ → Bool => x j) ⁻¹' {true})
    exact (measurable_pi_apply j) (measurableSet_singleton true)
  have hrepr : {x : ℕ → Bool | {j | x j = true}.Infinite} =
      ⋂ n : ℕ, ⋃ j : ℕ, {x : ℕ → Bool | n ≤ j ∧ x j = true} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    simpa [and_comm] using hinf_iff {j | x j = true}
  rw [hrepr]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro j
  by_cases hnj : n ≤ j
  · simpa [hnj] using (MeasurableSet.univ.inter (hcoord j))
  · simp [hnj]

/-- An independent iid sign sequence has a plus sign on every measurable infinite random set of
indices, almost surely. -/
theorem ae_exists_plus_on_infiniteRandomSet {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : I)
    (J : Ω → ℕ → Bool) (s : Ω → ℕ → Sign)
    (hJmeas : AEMeasurable J P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ =>
      bernoulliMeasure Sign.plus Sign.minus p) P)
    (hInd : IndepFun J s P)
    (hInfinite : ∀ᵐ ω ∂P, {j | J ω j = true}.Infinite)
    (hp0 : 0 < (p : ℝ)) :
    ∀ᵐ ω ∂P, ∃ j, J ω j = true ∧ s ω j = Sign.plus := by
  classical
  let μJ := P.map J
  let μs : Measure (ℕ → Sign) := Measure.infinitePi fun _ : ℕ =>
    bernoulliMeasure Sign.plus Sign.minus p
  have hJlaw : HasLaw J μJ P := ⟨hJmeas, rfl⟩
  have hSlaw : HasLaw s μs P := hs
  have hPairlaw : HasLaw (fun ω => (J ω, s ω)) (μJ.prod μs) P :=
    hInd.hasLaw_prod hJlaw hSlaw
  have hInfLaw : ∀ᵐ x ∂μJ, {j | x j = true}.Infinite :=
    (hJlaw.ae_iff (measurableSet_setOfPred.mp measurableSet_infiniteTrueSupport)).mp hInfinite
  have hminus : bernoulliMeasure Sign.plus Sign.minus p {Sign.minus} < 1 := by
    rw [bernoulliMeasure_apply_singleton_right p (by decide : Sign.plus ≠ Sign.minus)]
    apply ENNReal.coe_lt_one_iff.mpr
    exact_mod_cast (show ((σ p : I) : ℝ) < 1 by
      rw [unitInterval.coe_symm_eq]
      linarith)
  have hEventMeas : MeasurableSet {z : (ℕ → Bool) × (ℕ → Sign) |
      ∃ j, z.1 j = true ∧ z.2 j = Sign.plus} := by
    have hcoord (j : ℕ) : MeasurableSet {z : (ℕ → Bool) × (ℕ → Sign) |
        z.1 j = true ∧ z.2 j = Sign.plus} := by
      have hm1 : Measurable fun z : (ℕ → Bool) × (ℕ → Sign) => z.1 j :=
        (measurable_pi_apply j).comp measurable_fst
      have hm2 : Measurable fun z : (ℕ → Bool) × (ℕ → Sign) => z.2 j :=
        (measurable_pi_apply j).comp measurable_snd
      exact (measurableSet_singleton true).preimage hm1 |>.inter
        ((measurableSet_singleton Sign.plus).preimage hm2)
    have hrepr : {z : (ℕ → Bool) × (ℕ → Sign) |
        ∃ j, z.1 j = true ∧ z.2 j = Sign.plus} =
          ⋃ j : ℕ, {z | z.1 j = true ∧ z.2 j = Sign.plus} := by
      ext z
      simp
    rw [hrepr]
    exact MeasurableSet.iUnion hcoord
  have hProd : ∀ᵐ z : (ℕ → Bool) × (ℕ → Sign) ∂(μJ.prod μs),
      ∃ j, z.1 j = true ∧ z.2 j = Sign.plus := by
    rw [Measure.ae_prod_iff_ae_ae hEventMeas]
    filter_upwards [hInfLaw] with x hx
    have havoid := ae_exists_not_eq_on_infiniteSet
      (bernoulliMeasure Sign.plus Sign.minus p) Sign.minus hminus
      (J := {j | x j = true}) hx
    exact havoid.mono fun y hy => by
      rcases hy with ⟨j, hj, hne⟩
      refine ⟨j, hj, ?_⟩
      cases hsign : y j <;> simp_all
  exact (hPairlaw.ae_iff (measurableSet_setOfPred.1 hEventMeas)).2 hProd

/-- The measurable selector of the minimum on the `j`-th rational interval. -/
noncomputable def ratIntervalMinSelector (j : ℕ) : C(I, ℝ) → I :=
  Classical.choose (exists_measurable_ratIntervalMin j)

/-- On an interval with a unique minimizer, the selector returns that point. -/
theorem ratIntervalMinSelector_eq {j : ℕ} {f : C(I, ℝ)} {m : I}
    (hmin : IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m) :
    ratIntervalMinSelector j f = m :=
  (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 f m hmin

/-- Every strict interior local minimum is the unique minimum on some rational interval. -/
theorem exists_ratInterval_uniqueMin_of_strictLocalMin {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1)
    (hlocal : IsLocalMin (fun x : I => f x) m)
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f) :
    ∃ j : ℕ, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m := by
  obtain ⟨ε, hε, hstrictε⟩ := hstrict.1 m
    (by exact_mod_cast hm.1) (by exact_mod_cast hm.2) hlocal
  have hmlo : 0 < (m : ℝ) := by exact_mod_cast hm.1
  have hmhi : (m : ℝ) < 1 := by exact_mod_cast hm.2
  obtain ⟨a, ham, ham'⟩ := exists_rat_btwn (show (m : ℝ) - ε < (m : ℝ) by linarith)
  obtain ⟨b, hbm, hbm'⟩ := exists_rat_btwn (show (m : ℝ) < (m : ℝ) + ε by linarith)
  let j : ℕ := (Denumerable.eqv (ℚ × ℚ)) (a, b)
  have hj : Denumerable.ofNat (ℚ × ℚ) j = (a, b) := by
    exact (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, b)
  refine ⟨j, ?_⟩
  have huniq : IsUniqueMinOn f a b m := by
    refine ⟨ham', hbm, ?_⟩
    intro x hax hxb hxm
    have hxmlo : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
    have hxmhi : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
    have habs : |(x : ℝ) - (m : ℝ)| < ε := by
      rw [abs_lt]
      constructor <;> linarith
    have hdist : dist (x : ℝ) (m : ℝ) < ε := by simpa [Real.dist_eq] using habs
    exact hstrictε x hdist hxm
  change IsUniqueMinOn f (Denumerable.ofNat (ℚ × ℚ) j).1
    (Denumerable.ofNat (ℚ × ℚ) j).2 m
  rw [hj]
  exact huniq

/-- At index `j`, the measurable interval-minimum selector marks a retained large jump of the
tagged fragment. The predicate depends only on the path and tag, not on the signs. -/
noncomputable def qualifyingJumpIndex (j : ℕ) :
    Set (C(I, ℝ) × I) := by
  let m (z : C(I, ℝ) × I) : I := ratIntervalMinSelector j z.1
  let F (z : C(I, ℝ) × I) : ℝ := taggedFragmentLength z.1 z.2 (z.1 (m z))
  let FL (z : C(I, ℝ) × I) : ℝ := taggedFragmentLengthLeft z.1 z.2 (z.1 (m z))
  exact {z | IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z) ∧
    (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)) ∧
    m z ∈ Set.Ioo (0 : I) 1 ∧ 0 < z.1 (m z) ∧ F z < FL z ∧ 1 / 2 < F z}

/-- The selected qualifying-index predicate is measurable. -/
theorem measurableSet_qualifyingJumpIndex (j : ℕ) :
    MeasurableSet (qualifyingJumpIndex j) := by
  let m (z : C(I, ℝ) × I) : I := ratIntervalMinSelector j z.1
  let F (z : C(I, ℝ) × I) : ℝ := taggedFragmentLength z.1 z.2 (z.1 (m z))
  let FL (z : C(I, ℝ) × I) : ℝ := taggedFragmentLengthLeft z.1 z.2 (z.1 (m z))
  have hM : Measurable (ratIntervalMinSelector j) :=
    (Classical.choose_spec (exists_measurable_ratIntervalMin j)).1
  have hm : Measurable m := hM.comp measurable_fst
  have hEval : Measurable fun z : C(I, ℝ) × I => z.1 (m z) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk hm)
  have hUnique : MeasurableSet {z : C(I, ℝ) × I |
      IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z)} :=
    (measurableSet_uniqueMinOn_joint _ _).preimage (measurable_fst.prodMk hm)
  have hUniqueAt (i : ℕ) : MeasurableSet {z : C(I, ℝ) × I |
      IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} :=
    (measurableSet_uniqueMinOn_joint _ _).preimage (measurable_fst.prodMk hm)
  have hLeast : MeasurableSet {z : C(I, ℝ) × I |
      ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} := by
    have heq : {z : C(I, ℝ) × I |
        ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} =
          ⋂ i : ℕ, if i < j then
            {z : C(I, ℝ) × I | ¬ IsUniqueMinOn z.1 (ratInterval i).1
              (ratInterval i).2 (m z)} else Set.univ := by
      ext z
      simp
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    by_cases hij : i < j
    · have hnot : MeasurableSet {z : C(I, ℝ) × I |
          ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} := by
        simpa [Set.compl_ofPred] using (hUniqueAt i).compl
      simpa [hij] using hnot
    · simp [hij]
  have hmI : MeasurableSet {z : C(I, ℝ) × I | m z ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_Ioo.preimage hm
  have hpos : MeasurableSet {z : C(I, ℝ) × I | 0 < z.1 (m z)} :=
    measurableSet_lt measurable_const hEval
  have hF : Measurable F := measurable_taggedFragmentLength.comp
    (measurable_fst.prodMk (measurable_snd.prodMk hEval))
  have hFL : Measurable FL := measurable_taggedFragmentLengthLeft.comp
    (measurable_fst.prodMk (measurable_snd.prodMk hEval))
  have hgap : MeasurableSet {z : C(I, ℝ) × I | F z < FL z} :=
    measurableSet_lt hF hFL
  have hhalf : MeasurableSet {z : C(I, ℝ) × I | 1 / 2 < F z} :=
    measurableSet_lt measurable_const hF
  change MeasurableSet ({z | IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z)} ∩
    ({z | ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} ∩
      ({z | m z ∈ Set.Ioo (0 : I) 1} ∩
        ({z | 0 < z.1 (m z)} ∩ ({z | F z < FL z} ∩ {z | 1 / 2 < F z})))))
  exact hUnique.inter (hLeast.inter (hmI.inter (hpos.inter (hgap.inter hhalf))))

/-- A raw-path trace of the measurable qualifying-index set. -/
noncomputable def rawQualifyingIndexSet (j : ℕ) : Set ((I → ℝ) × I) :=
  Classical.choose (exists_trace_of_measurableSet (measurableSet_qualifyingJumpIndex j))

theorem measurableSet_rawQualifyingIndexSet (j : ℕ) :
    MeasurableSet (rawQualifyingIndexSet j) :=
  (Classical.choose_spec
    (exists_trace_of_measurableSet (measurableSet_qualifyingJumpIndex j))).1

theorem rawQualifyingIndexSet_trace (j : ℕ) (f : C(I, ℝ)) (t : I) :
    (((f : I → ℝ), t) ∈ rawQualifyingIndexSet j ↔ (f, t) ∈ qualifyingJumpIndex j) :=
  (Classical.choose_spec
    (exists_trace_of_measurableSet (measurableSet_qualifyingJumpIndex j))).2 f t

/-- Pathwise, infinitely many retained jump heights are represented by the measurable rational
interval selectors. -/
theorem infinite_qualifyingJumpIndices_of_denseLocalMinima {f : C(I, ℝ)} {t : I}
    (ht : t ∈ Set.Ioo (0 : I) 1) (h0 : f 0 = 0)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x)
    (hdense : Dense {x : I | IsLocalMin (fun y : I => f y) x})
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f) :
    Set.Infinite {j : ℕ | (f, t) ∈ qualifyingJumpIndex j} := by
  classical
  let J : Set ℕ := {j | (f, t) ∈ qualifyingJumpIndex j}
  let height : ℕ → ℝ := fun j => f (ratIntervalMinSelector j f)
  have hQ := infinite_qualifyingLocalMinValues_of_denseLocalMinima
    (f := f) (t := t) ht h0 hpos hdense hstrict
  have himage : {h : ℝ | ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      IsLocalMin (fun y : I => f y) m ∧ f m = h ∧ 0 < h ∧
      taggedFragmentLength f t h < taggedFragmentLengthLeft f t h ∧
      1 / 2 < taggedFragmentLength f t h} ⊆ height '' J := by
    intro h hh
    rcases hh with ⟨m, hmI, hlocal, rfl, hhpos, hjump, hhalf⟩
    obtain ⟨j₀, hunique₀⟩ := exists_ratInterval_uniqueMin_of_strictLocalMin hmI hlocal hstrict
    let Q : ℕ → Prop := fun i =>
      IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2 m
    have hQ : ∃ i, Q i := ⟨j₀, hunique₀⟩
    let j : ℕ := Nat.find hQ
    have hunique : Q j := Nat.find_spec hQ
    have hleast : ∀ i < j, ¬ Q i := by
      intro i hij hi
      have hmin := Nat.find_min' hQ hi
      omega
    have hsel : ratIntervalMinSelector j f = m := ratIntervalMinSelector_eq hunique
    have hj : j ∈ J := by
      change (f, t) ∈ qualifyingJumpIndex j
      simp only [qualifyingJumpIndex]
      dsimp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hsel] using hunique
      · simpa [Q, hsel] using hleast
      · simpa [hsel] using hmI
      · simpa [hsel] using hhpos
      · simpa [hsel] using hjump
      · simpa [hsel] using hhalf
    exact ⟨j, hj, by simp [height, hsel]⟩
  by_contra hnot
  have hJfinite : J.Finite := Set.not_infinite.mp hnot
  have himageFinite : (height '' J).Finite := hJfinite.image height
  have hQfinite := himageFinite.subset himage
  exact hQ hQfinite

/-- Almost surely the path-and-tag measurable index set is infinite. -/
theorem ae_infinite_qualifyingJumpIndices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (T : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hT : HasLaw T (volume : Measure I) P) :
    ∀ᵐ ω ∂P, {j : ℕ | (e ω, T ω) ∈ qualifyingJumpIndex j}.Infinite := by
  have hbad : volume {t : I | ¬ t ∈ Set.Ioo (0 : I) 1} = 0 := by
    have hsub : {t : I | ¬ t ∈ Set.Ioo (0 : I) 1} ⊆ ({0, 1} : Set I) := by
      intro t ht
      simp only [Set.mem_Ioo, not_and_or] at ht
      rcases ht with ht0 | ht1
      · have htEq : t = 0 := le_antisymm (le_of_not_gt ht0) t.property.1
        simp [htEq]
      · have htEq : t = 1 := le_antisymm t.property.2 (le_of_not_gt ht1)
        simp [htEq]
    have hpair : volume ({0, 1} : Set I) = 0 := by
      apply le_antisymm
      · calc
          volume ({0, 1} : Set I) = volume (({0} : Set I) ∪ {1}) := by congr 1
          _ ≤ volume ({0} : Set I) + volume ({1} : Set I) := measure_union_le _ _
          _ = 0 := by simp
      · exact bot_le
    exact measure_mono_null hsub hpair
  have hTinterior : ∀ᵐ ω ∂P, T ω ∈ Set.Ioo (0 : I) 1 := by
    exact (hT.ae_iff (measurableSet_setOfPred.1 measurableSet_Ioo)).2 (ae_iff.mpr hbad)
  filter_upwards [ae_regularPathBundle e he_meas he, hTinterior] with ω hpath hTω
  rcases hpath with ⟨hstrict, _, hdense, hpos, hend, _, _⟩
  exact infinite_qualifyingJumpIndices_of_denseLocalMinima (f := e ω) (t := T ω)
    hTω hend hpos hdense hstrict

/-- Gate T169, verbatim: an infinite measurable set of retained jump indices contains a plus
sign almost surely, so one of its qualifying heights is a positive branching height. -/
theorem clm3_positive_sign_choice (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) :
    ∀ᵐ ω ∂P, ∃ h : ℝ, 0 < h ∧ h ∈ branchingHeights (e ω) (s ω) Sign.plus ∧
      taggedFragmentLength (e ω) (T ω) h < taggedFragmentLengthLeft (e ω) (T ω) h ∧
      1 / 2 < taggedFragmentLength (e ω) (T ω) h := by
  classical
  have _hp1 := hp1
  let E : Ω → I → ℝ := fun ω t => e ω t
  have hEmeas : Measurable E := measurable_pi_iff.mpr he_meas
  have hXTind : IndepFun (fun ω => (E ω, T ω)) s P := by
    have h := indepFun_pair_left_right_of_pair_indep P E s T
      hEmeas.aemeasurable hs.aemeasurable hT.aemeasurable hes hTind.symm
    exact h
  let X : Ω → (I → ℝ) × I := fun ω => (E ω, T ω)
  let H : (I → ℝ) × I → ℕ → Bool := fun z j =>
    if z ∈ rawQualifyingIndexSet j then true else false
  have hH : Measurable H := by
    apply measurable_pi_iff.mpr
    intro j
    exact Measurable.ite (measurableSet_rawQualifyingIndexSet j)
      measurable_const measurable_const
  let J : Ω → ℕ → Bool := H ∘ X
  have hJmeas : AEMeasurable J P := hH.comp_aemeasurable
    (hEmeas.aemeasurable.prodMk hT.aemeasurable)
  have hJind : IndepFun J s P := by
    change (H ∘ X) ⟂ᵢ[P] s
    exact hXTind.comp hH measurable_id
  have hJinfinite : ∀ᵐ ω ∂P, {j | J ω j = true}.Infinite := by
    have h := ae_infinite_qualifyingJumpIndices e T he_meas he hT
    filter_upwards [h] with ω hω
    have hsets : {j | J ω j = true} =
        {j | (e ω, T ω) ∈ qualifyingJumpIndex j} := by
      ext j
      simpa [J, H, X, E] using rawQualifyingIndexSet_trace j (e ω) (T ω)
    rw [hsets]
    exact hω
  have hplus := ae_exists_plus_on_infiniteRandomSet P p J s hJmeas hs hJind hJinfinite hp0
  filter_upwards [hplus] with ω hω
  rcases hω with ⟨j, hj, hsign⟩
  have hraw : (E ω, T ω) ∈ rawQualifyingIndexSet j := by
    simpa [J, H, X] using hj
  have hq : (e ω, T ω) ∈ qualifyingJumpIndex j :=
    (rawQualifyingIndexSet_trace j (e ω) (T ω)).mp (by simpa [E] using hraw)
  rcases hq with ⟨hunique, hleast, hmI, hpos, hjump, hhalf⟩
  let m : I := ratIntervalMinSelector j (e ω)
  refine ⟨e ω m, hpos, ?_, hjump, hhalf⟩
  refine ⟨m, hmI, ?_, rfl⟩
  exact ⟨j, hunique, hleast, hsign⟩

end LISPowerLaw.Proofs.LowerBoundCells

end
