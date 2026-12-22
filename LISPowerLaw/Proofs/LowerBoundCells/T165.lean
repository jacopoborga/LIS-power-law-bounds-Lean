module

public import Mathlib
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity
public import LISPowerLaw.Proofs.LowerBoundCells.T162

/-! Finite laminar extraction used by the T165 disjoint-subset gate. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.FragmentCells
open scoped unitInterval ENNReal NNReal

/-- Every finite laminar family is covered by its maximal members, which are pairwise disjoint.
The family is represented as a `Finset` of sets, so repeated equal cells are counted once here. -/
theorem finiteLaminarFamily_maximalCover {α : Type*} (F : Finset (Set α))
    (hlaminar : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    ∃ M : Finset (Set α), (∀ A ∈ M, A ∈ F) ∧
      (∀ A ∈ F, ∃ B ∈ M, A ⊆ B) ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
  classical
  let M : Finset (Set α) := F.filter fun A => Maximal (· ∈ (F : Set (Set α))) A
  refine ⟨M, ?_, ?_, ?_⟩
  · intro A hA
    exact (Finset.mem_filter.mp hA).1
  · intro A hA
    obtain ⟨B, hAB, hBF, hBmax⟩ := F.exists_le_maximal hA
    exact ⟨B, Finset.mem_filter.mpr ⟨hBF, ⟨hBF, hBmax⟩⟩, hAB⟩
  · intro A hA B hB hne
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
    obtain ⟨_, hAmax⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨_, hBmax⟩ := (Finset.mem_filter.mp hB).2
    rcases hlaminar A hAF B hBF with hAB | hBA | hdisj
    · have hBA' : B ⊆ A := hAmax hBF hAB
      exact (hne (Set.Subset.antisymm hAB hBA')).elim
    · have hAB' : A ⊆ B := hBmax hAF hBA
      exact (hne (Set.Subset.antisymm hAB' hBA)).elim
    · exact hdisj

/-- Choose one index for each maximal cell in a finite family. Every original cell lies below a
chosen maximal cell, and the chosen indices inherit pairwise disjointness. -/
theorem finiteFamily_liftMaximalRepresentatives {ι α : Type*} [DecidableEq ι]
    (S : Finset ι) (C : ι → Set α) (M : Finset (Set α))
    (hrealized : ∀ A ∈ M, A ∈ S.image C)
    (hcovers : ∀ i ∈ S, ∃ A ∈ M, C i ⊆ A)
    (hdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    ∃ B : Finset ι,
      (∀ i ∈ B, i ∈ S) ∧
      B.image C = M ∧
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i ∈ S, ∃ j ∈ B, C i ⊆ C j) := by
  classical
  let αM := {A : Set α // A ∈ M}
  let rep : αM → ι := fun A => Classical.choose (Finset.mem_image.mp
    (hrealized A.val A.property))
  have hrep (A : αM) : rep A ∈ S ∧ C (rep A) = A.val :=
    Classical.choose_spec (Finset.mem_image.mp (hrealized A.val A.property))
  let B : Finset ι := M.attach.image rep
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ M.attach.image rep at hi
    rcases Finset.mem_image.mp hi with ⟨A, hA, hAi⟩
    rw [← hAi]
    exact (hrep A).1
  · ext A
    change A ∈ (M.attach.image rep).image C ↔ A ∈ M
    constructor
    · intro hA
      change A ∈ (M.attach.image rep).image C at hA
      rcases Finset.mem_image.mp hA with ⟨i, hi, hAi⟩
      change i ∈ M.attach.image rep at hi
      rcases Finset.mem_image.mp hi with ⟨a, ha, hai⟩
      have hAeq : A = a.val := by
        calc
          A = C i := hAi.symm
          _ = C (rep a) := by rw [hai]
          _ = a.val := (hrep a).2
      rw [hAeq]
      exact a.property
    · intro hA
      let a : αM := ⟨A, hA⟩
      refine Finset.mem_image.mpr ⟨rep a, ?_, (hrep a).2⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
  · intro i hi j hj hij
    change i ∈ M.attach.image rep at hi
    change j ∈ M.attach.image rep at hj
    rcases Finset.mem_image.mp hi with ⟨a, ha, hai⟩
    rcases Finset.mem_image.mp hj with ⟨b, hb, hbj⟩
    have hab : a.val ≠ b.val := by
      intro hab
      apply hij
      have : a = b := Subtype.ext hab
      subst b
      exact hai.symm.trans hbj
    have hdisj' := hdisj a.val a.property b.val b.property hab
    rw [← hai, ← hbj]
    rw [(hrep a).2, (hrep b).2]
    exact hdisj'
  · intro i hi
    obtain ⟨A, hA, hCiA⟩ := hcovers i hi
    let a : αM := ⟨A, hA⟩
    refine ⟨rep a, ?_, ?_⟩
    · change rep a ∈ M.attach.image rep
      exact Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
    · rw [(hrep a).2]
      exact hCiA

theorem finiteCoveredCard_le_mul_of_ncard {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S B : Finset ι) (x : ι → α) (C : ι → Set α) (k : ℝ)
    (hcover : ∀ i ∈ S, ∃ b ∈ B, x i ∈ C b)
    (hbound : ∀ b ∈ B, (Set.ncard {i | x i ∈ C b} : ℝ) < k) :
    (S.card : ℝ) ≤ k * B.card := by
  classical
  let occ : ι → Finset ι := fun b => Finset.univ.filter fun i => x i ∈ C b
  have hsub : S ⊆ B.biUnion occ := by
    intro i hi
    obtain ⟨b, hb, hbi⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩⟩
  have hcard : S.card ≤ (B.biUnion occ).card := Finset.card_le_card hsub
  have hlocal (b : ι) (hb : b ∈ B) : (occ b).card ≤ k := by
    have heq : (occ b).card = Set.ncard {i | x i ∈ C b} := by
      symm
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext i
      simp [occ]
    rw [heq]
    exact le_of_lt (hbound b hb)
  calc
    (S.card : ℝ) ≤ ((B.biUnion occ).card : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ (∑ b ∈ B, (occ b).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := B) (t := occ))
    _ ≤ ∑ b ∈ B, k := by
      apply Finset.sum_le_sum
      intro b hb
      exact hlocal b hb
    _ = k * B.card := by simp [mul_comm]

/-- Pathwise T165 extraction: regularity puts each sampled point in its own hitting cell, the
laminar maximal cells select disjoint surviving representatives, and occupancy bounds their
total number. -/
theorem finiteSurvivors_disjoint_subset {n : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign)
    (V : Fin n → I) (ε : Set.Ioi (0 : ℝ)) (k : ℝ)
    (hregular : ∀ i, IsRegularPoint f (V i))
    (hpositive : ∀ i, 0 < f (V i))
    (hoccupancy : ∀ i : Fin n,
      (Set.ncard {j : Fin n | V j ∈
        taggedCell f (V i) (taggedHittingTime f (V i) ε)} : ℝ) < k) :
    ∃ B : Finset (Fin n),
      (∀ i ∈ B, (taggedHittingTime f (V i) ε : EReal) < taggedKillingHeight f s (V i)) ∧
      (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
        (taggedHittingTime f (V i) ε : EReal) < taggedKillingHeight f s (V i)).card : ℝ) ≤
        k * B.card ∧
      ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
        Disjoint (taggedCell f (V i) (taggedHittingTime f (V i) ε))
          (taggedCell f (V j) (taggedHittingTime f (V j) ε)) := by
  classical
  let cell : Fin n → Set I := fun i =>
    taggedCell f (V i) (taggedHittingTime f (V i) ε)
  let survivors : Finset (Fin n) := Finset.univ.filter fun i =>
    (taggedHittingTime f (V i) ε : EReal) < taggedKillingHeight f s (V i)
  have hfamilyLaminar : ∀ A ∈ survivors.image cell, ∀ B ∈ survivors.image cell,
      A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    by_cases hhit : taggedHittingTime f (V i) ε ≤ taggedHittingTime f (V j) ε
    · rcases taggedCell_subset_or_disjoint f (V i) (V j) hhit with hsub | hdisj
      · exact Or.inr (Or.inl (by simpa [cell] using hsub))
      · exact Or.inr (Or.inr (by simpa [cell] using hdisj.symm))
    · have hji : taggedHittingTime f (V j) ε ≤ taggedHittingTime f (V i) ε := le_of_not_ge hhit
      rcases taggedCell_subset_or_disjoint f (V j) (V i) hji with hsub | hdisj
      · exact Or.inl (by simpa [cell] using hsub)
      · exact Or.inr (Or.inr (by simpa [cell] using hdisj))
  obtain ⟨M, hMF, hMcover, hMdisj⟩ :=
    finiteLaminarFamily_maximalCover (survivors.image cell) hfamilyLaminar
  have hrealized : ∀ A ∈ M, A ∈ survivors.image cell := by
    intro A hA
    exact hMF A hA
  have hcoverCells : ∀ i ∈ survivors, ∃ A ∈ M, cell i ⊆ A := by
    intro i hi
    obtain ⟨A, hA, hAi⟩ := hMcover (cell i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact ⟨A, hA, hAi⟩
  obtain ⟨B, hBsurvive, hBimage, hBdisj, hBcover⟩ :=
    finiteFamily_liftMaximalRepresentatives survivors cell M hrealized hcoverCells hMdisj
  have hBbound : ∀ b ∈ B, (Set.ncard {j : Fin n | V j ∈ cell b} : ℝ) < k := by
    intro b hb
    simpa [cell] using hoccupancy b
  have hcountCover : ∀ i ∈ survivors, ∃ b ∈ B, V i ∈ cell b := by
    intro i hi
    obtain ⟨b, hb, hsub⟩ := hBcover i hi
    exact ⟨b, hb, hsub (taggedHittingTime_lt_of_isRegularPoint
      (hregular i) (hpositive i) ε).2⟩
  have hcard := finiteCoveredCard_le_mul_of_ncard survivors B V cell k hcountCover hBbound
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (hBsurvive i hi)).2
  · simpa [survivors] using hcard
  · exact hBdisj

/-- Every coordinate in a finite iid uniform sample is a regular point of an independent
excursion/sign state, almost surely. -/
theorem ae_finiteSample_regularPoints {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : AEMeasurable s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, IsRegularPoint (e ω) (V i ω) := by
  have heC : Measurable e := Regularity.measurable_continuous_sample he_meas
  have hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0 :=
    Regularity.ae_volume_not_isRegularPoint he_meas he
  have hregAll : ∀ᵐ ω ∂P, ∀ i : Fin n, IsRegularPoint (e ω) (V i ω) := by
    apply ae_all_iff.2
    intro i
    exact Lemma22.ae_sampled_point_regular e s V heC hs hV
      (LawTransfer.indepFun_continuousState_of_raw e s V hVind) hR1 i
  exact hregAll

/-- Gate T165, verbatim: almost surely, an occupancy bound yields a disjoint family of surviving
tagged cells whose size controls the number of survivors. -/
theorem lwbound_disjoint_subset (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P) :
    ∀ (ε : Set.Ioi (0 : ℝ)) (n : ℕ) (k : ℝ), ∀ᵐ ω ∂P,
      (∀ i : Fin n, (Set.ncard {j : Fin n | V j ω ∈
        taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε)} : ℝ) < k) →
      ∃ B : Finset (Fin n),
        (∀ i ∈ B, (taggedHittingTime (e ω) (V i ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V i ω)) ∧
        (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ε : EReal) <
            taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ) ≤ k * B.card ∧
        ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
          Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
            (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε)) := by
  have _hp0 : 0 < (p : ℝ) := hp0
  have _hp1 : (p : ℝ) < 1 := hp1
  have _hes := hes
  intro ε n k
  have hregular := ae_finiteSample_regularPoints (n := n) e s V he_meas he hs.aemeasurable hV hVind
  have hpaths := ae_regularPathBundle e he_meas he
  filter_upwards [hregular, hpaths] with ω hreg hpath
  intro hoccupancy
  rcases hpath with ⟨_, _, _, hpositive, _, _, _⟩
  have hpositiveSamples : ∀ i : Fin n, 0 < e ω (V i ω) := by
    intro i
    have hInterior := IsRegularPoint.mem_Ioo (hreg i)
    apply hpositive (V i ω)
    · exact_mod_cast hInterior.1
    · exact_mod_cast hInterior.2
  exact finiteSurvivors_disjoint_subset (e ω) (s ω) (fun i => V i ω) ε k hreg
    hpositiveSamples hoccupancy

end LISPowerLaw.Proofs.LowerBoundCells

end
