module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.CellGeometry
public import LISPowerLaw.Proofs.BalancedCells.SplitCellBasics
public import LISPowerLaw.Proofs.BalancedCells.DiscardRule
public import LISPowerLaw.Frozen.D109_retainedIndices
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A sample set ordered by the excursion coordinate cannot have one of its own points
discarded by the rule that bisects each negative split. -/
theorem mem_retainedIndices_of_mem_increasingSet {n : ℕ} (f : C(I, ℝ))
    (s : ℕ → Sign) (u : Fin n → I) (K : Set (Fin n)) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (k : ℕ) (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hpair : ∀ i j : Fin n, i ≠ j →
      (ExcPrec f s (u i) (u j) ↔ excPsi f s (u i) < excPsi f s (u j)))
    (hK : ∀ i ∈ K, ∀ j ∈ K, u i < u j → excPsi f s (u i) < excPsi f s (u j))
    {i : Fin n} (hi : i ∈ K) :
    i ∈ retainedIndices f s r u K k := by
  classical
  change NotDiscardedUpTo f s (discardRuleOf f (u '' K)) r (u i) k
  intro m hm hsg hsplit hheight hdiscard
  let hmS := minSign_splitCellWitness f s m Sign.minus hm hsg
  let C := splitCell f m hmS
  let O := u '' K
  have huiO : u i ∈ O := ⟨i, hi, rfl⟩
  have hsplitOrd : C.OrdConnected := by
    dsimp [C]
    apply interior_ordConnected_of_ordConnected
    exact Set.ordConnected_biInter fun l hl =>
      LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell f m l
  unfold discardRuleOf at hdiscard
  change (u i) ∈ (if (O ∩ (C ∩ Set.Iio m)).Nonempty then
    C ∩ Set.Ioi m else C ∩ Set.Iio m) at hdiscard
  by_cases hleft : (O ∩ (C ∩ Set.Iio m)).Nonempty
  · rw [ite_eq_left hleft] at hdiscard
    rcases hdiscard with ⟨hiSplit, himRight⟩
    obtain ⟨v, hvO, hvLeft⟩ := hleft
    change v ∈ u '' K at hvO
    obtain ⟨j, hjK, hju⟩ := hvO
    have hjLeft : u j ∈ C ∩ Set.Iio m := hju ▸ hvLeft
    have hji : j ≠ i := by
      intro heq
      subst j
      exact (not_lt_of_ge (le_of_lt himRight)) hjLeft.2
    have hjiOrder : u j < u i := by
      exact lt_trans hjLeft.2 himRight
    have hmin : ∀ z : I, u j ≤ z → z ≤ u i → z ≠ m → f m < f z := by
      intro z hzj hzi hzm
      have hzSeg : z ∈ Set.uIcc (u j) (u i) := Set.mem_uIcc_of_le hzj hzi
      have hzC : z ∈ C := hsplitOrd.uIcc_subset hjLeft.1 hiSplit hzSeg
      exact LISPowerLaw.Proofs.FragmentCells.splitCell_value_strict hmS hf hzC hzm
    have hbetween : MinBetween f s (u j) (u i) Sign.minus :=
      ⟨hjiOrder, m, hjLeft.2, himRight, hmin, hsg⟩
    have hprec : ExcPrec f s (u i) (u j) := Or.inr hbetween
    have hps := (hpair i j hji.symm).1 hprec
    exact (lt_asymm hps (hK j hjK i hi hjiOrder))
  · rw [ite_eq_right hleft] at hdiscard
    rcases hdiscard with ⟨hiSplit, hiLeft⟩
    exact hleft ⟨u i, huiO, ⟨hiSplit, hiLeft⟩⟩

theorem lis_le_card_retained (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (K : (n : ℕ) → Ω → Set (Fin n))
    (hK : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∀ i ∈ K n ω, ∀ j ∈ K n ω, U i ω < U j ω →
        excPsi (e ω) (s ω) (U i ω) < excPsi (e ω) (s ω) (U j ω)) ∧
      Set.ncard (K n ω) =
        permLIS (inducedPerm fun i : Fin n => (U i ω, excPsi (e ω) (s ω) (U i ω))))
    (r : Set.Ioo (1 / 2 : ℝ) 1) (n k : ℕ) :
    ∀ᵐ ω ∂P,
      ((permLIS (inducedPerm fun i : Fin n => (U i ω, excPsi (e ω) (s ω) (U i ω))) : ℕ) : ℝ) ≤
        ((Set.ncard (retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω) k) : ℕ) :
          ℝ) := by
  classical
  have hpair : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
      (ExcPrec (e ω) (s ω) (U i ω) (U j ω) ↔
        excPsi (e ω) (s ω) (U i ω) < excPsi (e ω) (s ω) (U j ω)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i ≠ j
    · filter_upwards [LISPowerLaw.Proofs.GateLemmas.excPrec_iff_excPsi_lt p hp0 hp1 P e s U
        he_meas he hs hes hU hU_ind i.val j.val (by
          intro h
          exact hij (Fin.ext h))] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun _ hne => False.elim (hij hne)
  have hprops := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  filter_upwards [hK n, hpair, hprops] with ω hKω hpairω hprop
  rcases hKω with ⟨hKorder, hKcard⟩
  let R := retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω) k
  have hsub : K n ω ⊆ R := by
    intro i hi
    exact mem_retainedIndices_of_mem_increasingSet (e ω) (s ω)
      (fun j : Fin n => U j ω) (K n ω) r k hprop
      (fun i j hij => hpairω i j hij)
      (fun i hi j hj hij => hKorder i hi j hj hij) hi
  have hle : (K n ω).ncard ≤ R.ncard := Set.ncard_le_ncard hsub
  have hle' : permLIS (inducedPerm fun i : Fin n =>
      (U i ω, excPsi (e ω) (s ω) (U i ω))) ≤ R.ncard := by
    rw [← hKcard]
    exact hle
  exact_mod_cast hle'

end LISPowerLaw.Proofs.BalancedCells

end
