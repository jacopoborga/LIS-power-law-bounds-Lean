module

public import LISPowerLaw.Proofs.StrongBranching.ChildRecord
public import LISPowerLaw.Proofs.StrongBranching.DyadicBR1
public import LISPowerLaw.Proofs.StrongBranching.PastNullMeasurable
public import LISPowerLaw.Proofs.StrongBranching.EventualDyadicGood

/-! Sum the fixed-height branching identities on the good portion of each dyadic mesh. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open Branching

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

def sampleRecords (e : Ω → C(I, ℝ)) (s : Ω → Marks) (U : Fin k → Ω → I)
    (J : Finset (Fin k)) (ω : Ω) (h : ℝ) (i : J) : Record :=
  childRecord (e ω) (s ω) (U i ω) h

def goodMesh (e : Ω → C(I, ℝ)) (U : Fin k → Ω → I) (τ : Ω → EReal)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (A : Set Ω) (n : ℕ) : Set Ω :=
  A ∩ {ω | (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
      (dyadicCeiling (τ ω).toReal n)) ∧
    ∀ i ∈ J, ∀ j ∈ J, (U j ω ∈ taggedCell (e ω) (U i ω)
      (dyadicCeiling (τ ω).toReal n) ↔ π i = π j)}

def referenceLaw (P : Measure Ω) (e : Ω → C(I, ℝ)) (s : Ω → Marks)
    (J : Finset (Fin k)) (π : Fin k → Fin k) : Measure (J → Record) :=
  ((Measure.pi fun _ : Fin k => P.map fun ω => full (e ω) (s ω)).prod
    (Measure.pi fun _ : J => uniformReal)).map (fun z i => (z.1 (π i), z.2 i))

theorem lintegral_referenceLaw (P : Measure Ω) (e : Ω → C(I, ℝ)) (s : Ω → Marks)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (φ : (J → Record) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂referenceLaw P e s J π =
      ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin k => P.map fun ω => full (e ω) (s ω)).prod
          (Measure.pi fun _ : J => uniformReal)) := by
  exact lintegral_map hφ (by fun_prop)

theorem aemeasurable_sampleRecords {P : Measure Ω} (e : Ω → C(I, ℝ)) (s : Ω → Marks)
    (U : Fin k → Ω → I) (he : Measurable e) (hs : AEMeasurable s P)
    (hU : AEMeasurable (fun ω i => U i ω) P) (J : Finset (Fin k)) (h : ℝ) :
    AEMeasurable (fun ω => sampleRecords e s U J ω h) P := by
  refine aemeasurable_pi_iff.mpr fun i => ?_
  exact (measurable_childRecord h).comp_aemeasurable
    ((he.aemeasurable.prodMk ((measurable_pi_apply i.val).comp_aemeasurable hU)).prodMk hs)

/-- The dyadic child map is measurable on the finite stopping event, including on the
meshes where some living tags have not yet appeared. -/
theorem aemeasurable_dyadic_records {P : Measure Ω} (p : I)
    (e : Ω → C(I, ℝ)) (s : Ω → Marks) (U : Fin k → Ω → I)
    (he : Measurable e)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (τ : Ω → EReal) (J : Finset (Fin k)) (A : Set Ω)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))
    (hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal))
    (hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal) (n : ℕ) :
    AEMeasurable (fun ω => sampleRecords e s U J ω (dyadicCeiling (τ ω).toReal n))
      (P.restrict A) := by
  rw [← dyadicCeiling_strata_iUnion_eq (fun ω => (τ ω).toReal) A n, aemeasurable_iUnion_iff]
  intro m
  let h := (m : ℝ) / 2 ^ n
  have ht := measurableSet_finiteDyadicCeilingStratum e s U τ A n m hfinite hnonneg hAτ
  have hm := nullMeasurableSet_branchingPast p e s k U he hs hU h (by unfold h; positivity) _ ht
  refine (aemeasurable_sampleRecords e s U he hs.aemeasurable hU.aemeasurable J h).restrict.congr ?_
  filter_upwards [ae_restrict_mem₀ hm] with ω hω
  exact congrArg (sampleRecords e s U J ω) hω.2.symm

/-- The good mesh is null-measurable and its joint law has the BR1 factor. -/
theorem goodMesh_law
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (k : ℕ) (U : Fin k → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (τ : Ω → EReal)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (A : Set Ω) (hA : MeasurableSet A)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))
    (hAJ : ∀ ω ∈ A, ∃ h : ℝ, τ ω = h ∧ 0 ≤ h ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J, (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j))
    (n : ℕ) :
    NullMeasurableSet (goodMesh e U τ J π A n) (P.restrict A) ∧
    ∀ φ : (J → Record) → ℝ≥0∞, Measurable φ →
      ∫⁻ ω in goodMesh e U τ J π A n, φ (sampleRecords e s U J ω
        (dyadicCeiling (τ ω).toReal n)) ∂P.restrict A =
      P.restrict A (goodMesh e U τ J π A n) * ∫⁻ z, φ z ∂referenceLaw P e s J π := by
  let B := goodMesh e U τ J π A n
  let x := fun ω => (τ ω).toReal
  let H := fun m : ℕ => (m : ℝ) / 2 ^ n
  let D := fun m => B ∩ {ω | dyadicCeiling (x ω) n = H m}
  let E := fun m => A ∩ {ω | dyadicCeiling (x ω) n = H m} ∩
    {ω | (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) (H m)) ∧
      ∀ i ∈ J, ∀ j ∈ J, (U j ω ∈ taggedCell (e ω) (U i ω) (H m) ↔ π i = π j)}
  have heq (m) : D m = E m := by
    ext ω
    constructor
    · rintro ⟨⟨ha, hg⟩, hω⟩
      refine ⟨⟨ha, hω⟩, ?_⟩
      rw [← hω]
      exact hg
    · rintro ⟨⟨ha, hω⟩, hg⟩
      refine ⟨⟨ha, ?_⟩, hω⟩
      simp only [Set.mem_ofPred_eq]
      rw [show dyadicCeiling (τ ω).toReal n = H m from hω]
      exact hg
  have hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal) := by
    intro ω hω
    obtain ⟨r, hr, _⟩ := hAJ ω hω
    exact ⟨r, hr⟩
  have hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal := by
    intro ω hω
    obtain ⟨r, hr, hr0, _⟩ := hAJ ω hω
    simpa only [hr, EReal.toReal_coe] using hr0
  have hm (m) : NullMeasurableSet (D m) P := by
    rw [heq]
    exact nullMeasurableSet_branchingPast p e s k U
      (ContinuousMap.measurable_iff_eval.mpr he_meas) hs hU (H m) (by unfold H; positivity) _
      (measurableSet_finiteDyadic_hAJStratum e s U τ A n m J π hfinite hnonneg hAτ)
  have hsub : B ⊆ A := Set.inter_subset_left
  constructor
  · have hB : NullMeasurableSet B P := by
      rw [← dyadicCeiling_strata_iUnion_eq x B n]
      exact NullMeasurableSet.iUnion hm
    exact hB.mono Measure.restrict_le_self
  intro φ hφ
  rw [Measure.restrict_restrict_of_subset hsub, Measure.restrict_apply' hA,
    Set.inter_eq_self_of_subset_left hsub, lintegral_referenceLaw _ _ _ _ _ _ hφ]
  refine lintegral_dyadicCeiling_strata_mul P x B n _ _ hm fun m => ?_
  change ∫⁻ ω in D m, φ (sampleRecords e s U J ω (dyadicCeiling (x ω) n)) ∂P = P (D m) * _
  have hpiece := excursion_branching_fixed_dyadicGoodStratum P p hp0 hp1 e s k U he_meas he
    hs hes hU hU_ind τ A n m J π hAτ hAJ φ hφ
  refine Eq.trans (b := ∫⁻ ω in D m, φ (sampleRecords e s U J ω (H m)) ∂P)
    (setLIntegral_congr_fun₀ (hm m) fun ω hω => congrArg φ
      (congrArg (sampleRecords e s U J ω) hω.2)) ?_
  rw [heq]
  exact hpiece

end

end LISPowerLaw.Proofs.StrongBranching

end
