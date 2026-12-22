module

public import LISPowerLaw.Frozen.T161_excPrec_iff_excPsi_lt
public import LISPowerLaw.Frozen.T162_clm1_selection_rule
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.ChildLaw.T175Permutations

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.LawForms

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Lemma 4.2, the identity permutation on each disjoint surviving subfamily. -/
theorem lem4_2_increasing_permutation (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P) :
    ∀ (n : ℕ) (hn : 0 < n),
      let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
      ∀ᵐ ω ∂P, ∀ Λ : Finset (Fin n),
        (∀ i ∈ Λ, (taggedHittingTime (e ω) (V i ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V i ω)) →
        (Λ : Set (Fin n)).Pairwise (fun i j =>
          Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
            (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε))) →
        (inducedPerm fun k : Fin Λ.card =>
          let t := V (Λ.orderEmbOfFin rfl k) ω
          (t, excPsi (e ω) (s ω) t)) = 1 := by
  intro n hn
  let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
  have hsel : ∀ᵐ ω ∂P, ∀ i j : ℕ,
      ((taggedHittingTime (e ω) (V i ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)) →
      ((taggedHittingTime (e ω) (V j ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V j ω)) →
      Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
        (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε)) →
      V i ω < V j ω → ExcPrec (e ω) (s ω) (V i ω) (V j ω) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      LISPowerLaw.Gates.W2.clm1_selection_rule p hp0 hp1 P e s V he_meas he hs hes hV hVind ε i j]
      with ω hω
    exact hω
  have hrel : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j →
      (ExcPrec (e ω) (s ω) (V i ω) (V j ω) ↔ excPsi (e ω) (s ω) (V i ω) <
        excPsi (e ω) (s ω) (V j ω)) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun ω h => (h hij).elim
    · filter_upwards [LISPowerLaw.Gates.W2.excPrec_iff_excPsi_lt p hp0 hp1 P e s V
        he_meas he hs hes hV hVind i j hij] with ω hω hneq
      exact hω
  have hne : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → V i ω ≠ V j ω := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun ω h => (h hij).elim
    · filter_upwards [LISPowerLaw.Proofs.Lemma22.ae_iid_coordinates_ne V hV hij] with ω hω
      exact fun _ => hω
  filter_upwards [hsel, hrel, hne] with ω hselω hrelω hneω
  intro Λ hsurv hdisj
  let A : Fin Λ.card ↪o Fin n := Λ.orderEmbOfFin rfl
  let z : Fin Λ.card → I × I := fun k =>
    (V (A k) ω, excPsi (e ω) (s ω) (V (A k) ω))
  let x : Fin Λ.card → I := fun k => (z k).1
  let y : Fin Λ.card → I := fun k => (z k).2
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hneab
    have hneA : (A a : ℕ) ≠ (A b : ℕ) := by
      intro h
      apply hneab
      exact A.injective (Fin.ext h)
    exact (hneω (A a) (A b) hneA) (by simpa [x, z] using hab)
  have hforward : ∀ a b : Fin Λ.card, x a < x b → y a < y b := by
    intro a b hab
    have habne : (A a : ℕ) ≠ (A b : ℕ) := by
      intro heq
      have hfin : A a = A b := Fin.ext heq
      have hVeq : V (A a) ω = V (A b) ω := congrArg (fun k : Fin n => V k ω) hfin
      exact (ne_of_lt hab) (by simpa [x, z] using hVeq)
    have hsa := hsurv (A a) (Λ.orderEmbOfFin_mem rfl a)
    have hsb := hsurv (A b) (Λ.orderEmbOfFin_mem rfl b)
    have habneFin : A a ≠ A b := fun h => habne (congrArg Fin.val h)
    have hdis := hdisj (Λ.orderEmbOfFin_mem rfl a)
      (Λ.orderEmbOfFin_mem rfl b) habneFin
    have hsel' := hselω (A a) (A b) hsa hsb hdis hab
    exact (hrelω (A a) (A b) habne).mp hsel'
  have hxy : ∀ a b, x a ≤ x b ↔ y a ≤ y b := by
    intro a b
    constructor
    · intro hab
      by_cases heq : a = b
      · simp [heq]
      · have hlt : x a < x b := lt_of_le_of_ne hab (fun h => heq (hinj h))
        exact le_of_lt (hforward a b hlt)
    · intro hab
      by_cases heq : a = b
      · simp [heq]
      · by_contra hnot
        have hlt : x b < x a := lt_of_not_ge hnot
        have hylt := hforward b a hlt
        exact (not_lt_of_ge hab) hylt
  have hsort := LISPowerLaw.Proofs.ChildLaw.tupleSort_eq_of_le_iff x y hxy
  change (Tuple.sort x).trans (Tuple.sort y).symm = 1
  rw [hsort]
  ext i
  simp

end LISPowerLaw.Proofs.Paper.LawForms

end
