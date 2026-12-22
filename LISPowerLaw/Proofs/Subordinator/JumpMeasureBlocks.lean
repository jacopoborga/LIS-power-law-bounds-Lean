module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureAtoms
public import LISPowerLaw.Proofs.PoissonRM.All
public import LISPowerLaw.Proofs.PoissonTime.Subordinator

/-!
Identify the atoms in the countable Poisson construction. A zero-rate block selects
no samples. In positive-rate blocks, use the diffuse marginal within each block
and the product law for every pair of different blocks. Flatten the selected
samples into one countable family to recover the driving measure from its path.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open LISPowerLaw.Proofs.PoissonRM
open scoped unitInterval ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

private theorem block_sample_map (r : ℝ≥0) (ρ : Measure α) [IsProbabilityMeasure ρ] (k : ℕ) :
    (finitePoissonBlockProbability r ρ).map (fun w => w.1 k) = ρ := by
  rw [show (fun w : (ℕ → α) × ℕ => w.1 k) = (fun x : ℕ → α => x k) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_fst,
    (hasLaw_finitePoissonBlockSamples r ρ).2, Measure.infinitePi_map_eval]

private theorem block_selected_times (r : ℝ≥0) (ρ : Measure α) [IsProbabilityMeasure ρ]
    (time : α → ℝ≥0) (htime : Measurable time)
    (hd : 0 < r → ∀ t, ρ {a | time a = t} = 0) :
    ∀ᵐ w ∂finitePoissonBlockProbability r ρ,
      (∀ k : Fin w.2, 0 < r ∧ 0 < time (w.1 k)) ∧
      Function.Injective (fun k : Fin w.2 => time (w.1 k)) := by
  rcases eq_or_lt_of_le (show 0 ≤ r from bot_le) with hr | hr
  · subst r
    have hzero : ∀ᵐ n ∂poissonMeasure 0, n = 0 := by
      rw [ae_iff_prob_eq_one (by fun_prop)]
      change poissonMeasure 0 {0} = 1
      simp [poissonMeasure_singleton]
    have hcount : ∀ᵐ w ∂finitePoissonBlockProbability 0 ρ, w.2 = 0 := by
      apply ae_of_ae_map (hasLaw_finitePoissonBlockCount 0 ρ).1 (p := fun n => n = 0)
      rw [(hasLaw_finitePoissonBlockCount 0 ρ).2]
      exact hzero
    filter_upwards [hcount] with w hw
    have hnone (k : Fin w.2) : False := Nat.not_lt_zero k.val (hw ▸ k.isLt)
    exact ⟨fun k => (hnone k).elim, fun k => (hnone k).elim⟩
  · have hp : ∀ᵐ w ∂finitePoissonBlockProbability r ρ, ∀ k : ℕ, 0 < time (w.1 k) := by
      rw [ae_all_iff]
      intro k
      apply ae_of_ae_map (f := fun w : (ℕ → α) × ℕ => w.1 k) (by fun_prop)
        (p := fun a => 0 < time a)
      rw [block_sample_map]
      exact (measure_eq_zero_iff_ae_notMem.mp (hd hr 0)).mono fun _ h => pos_iff_ne_zero.mpr h
    filter_upwards [hp, finitePoissonBlock_ae_time_injective r ρ time htime (hd hr)]
      with w hw hi
    exact ⟨fun k => ⟨hr, hw k⟩, hi⟩

private theorem block_samples_ne (r : ℕ → ℝ≥0) (ρ : ℕ → Measure α)
    [∀ i, IsProbabilityMeasure (ρ i)] (time : α → ℝ≥0) (htime : Measurable time)
    (hd : ∀ i, 0 < r i → ∀ t, ρ i {a | time a = t} = 0)
    (i j : ℕ) (hij : i ≠ j) (hj : 0 < r j) (k l : ℕ) :
    ∀ᵐ w ∂countablePoissonBlockProbability r ρ, time ((w i).1 k) ≠ time ((w j).1 l) := by
  let B := fun n => finitePoissonBlockProbability (r n) (ρ n)
  let f := fun w : (ℕ → α) × ℕ => w.1 k
  let g := fun w : (ℕ → α) × ℕ => w.1 l
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  let pair := fun w : ℕ → (ℕ → α) × ℕ => (w i, w j)
  have hpair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hm : (Measure.infinitePi B).map (Prod.map f g ∘ pair) = (ρ i).prod (ρ j) := by
    rw [← Measure.map_map (hf.prodMap hg) hpair,
      show (Measure.infinitePi B).map pair = (B i).prod (B j) from
        Measure.infinitePi_map_eval_prod (hij := hij),
      ← Measure.map_prod_map _ _ hf hg]
    exact congrArg₂ Measure.prod (block_sample_map (r i) (ρ i) k) (block_sample_map (r j) (ρ j) l)
  apply ae_of_ae_map (μ := Measure.infinitePi B) ((hf.prodMap hg).comp hpair).aemeasurable
    (p := fun z => time z.1 ≠ time z.2)
  rw [hm]
  exact measure_eq_zero_iff_ae_notMem.mp
    (measure_prod_eq_time_zero_of_right_diffuse (ρ i) (ρ j) time htime (hd j hj))

/-- All selected atoms in the independent Poisson blocks have distinct positive times. -/
theorem ae_countablePoissonBlock_times (r : ℕ → ℝ≥0) (ρ : ℕ → Measure α)
    [∀ i, IsProbabilityMeasure (ρ i)] (time : α → ℝ≥0) (htime : Measurable time)
    (hd : ∀ i, 0 < r i → ∀ t, ρ i {a | time a = t} = 0) :
    ∀ᵐ w ∂countablePoissonBlockProbability r ρ,
      (∀ p : Σ i, Fin (w i).2, 0 < time ((w p.1).1 p.2)) ∧
      Function.Injective (fun p : Σ i, Fin (w i).2 => time ((w p.1).1 p.2)) := by
  have hlocal : ∀ᵐ w ∂countablePoissonBlockProbability r ρ, ∀ i,
      (∀ k : Fin (w i).2, 0 < r i ∧ 0 < time ((w i).1 k)) ∧
      Function.Injective (fun k : Fin (w i).2 => time ((w i).1 k)) := by
    rw [ae_all_iff]
    intro i
    apply ae_of_ae_map (μ := countablePoissonBlockProbability r ρ) (measurable_pi_apply i).aemeasurable
      (p := fun v : (ℕ → α) × ℕ => (∀ k : Fin v.2, 0 < r i ∧ 0 < time (v.1 k)) ∧
        Function.Injective (fun k : Fin v.2 => time (v.1 k)))
    rw [countablePoissonBlockProbability, Measure.infinitePi_map_eval]
    exact block_selected_times (r i) (ρ i) time htime (hd i)
  have hcross : ∀ᵐ w ∂countablePoissonBlockProbability r ρ,
      ∀ i j k l : ℕ, i ≠ j → 0 < r j → time ((w i).1 k) ≠ time ((w j).1 l) := by
    simp only [ae_all_iff]
    intro i j k l hij hj
    exact block_samples_ne r ρ time htime hd i j hij hj k l
  filter_upwards [hlocal, hcross] with w hw hc
  refine ⟨fun p => ((hw p.1).1 p.2).2, ?_⟩
  rintro ⟨i, k⟩ ⟨j, l⟩ he
  have hij : i = j := by
    by_contra hne
    exact hc i j k l hne ((hw j).1 l).1 he
  subst j
  exact congrArg (Sigma.mk i) ((hw i).2 he)

/-- Flatten the selected samples of all blocks into one family of point masses. -/
theorem countablePoissonBlockN_eq_sum_dirac (w : ℕ → (ℕ → α) × ℕ) :
    countablePoissonBlockN w =
      Measure.sum (fun p : Σ i, Fin (w i).2 => Measure.dirac ((w p.1).1 p.2)) := by
  ext s hs
  rw [countablePoissonBlockN, Measure.sum_apply _ hs, Measure.sum_apply _ hs, tsum_sigma']
  apply tsum_congr
  intro i
  rw [finitePoissonBlockN, finitePointMeasure, ← Measure.sum_fintype, Measure.sum_apply _ hs]

/-- A reference subordinator on the independent block space, with all its jumps
identified simultaneously with the selected samples. -/
theorem exists_poisson_jump_reference {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    ∃ (P : Measure (ℕ → (ℕ → ℝ≥0 × Set.Ioi (0 : ℝ)) × ℕ)) (Y : ℝ≥0 → _ → ℝ),
      IsSubordinatorLM Y P ν ∧
      IsLaplacePRM countablePoissonBlockN P (lebesgueNNRealM.prod ν) ∧
      ∀ᵐ w ∂P, countablePoissonBlockN w = pathJumpMeasure (fun t => Y t w) := by
  let μ := lebesgueNNRealM.prod ν
  obtain ⟨B, hB, hd, hu, hf⟩ := exists_disjoint_finiteMeasure_partition μ
  let m := fun i => finiteMeasure_restrictBlock μ (B i) (hf i)
  let r := fun i => (m i).mass
  let ρ := fun i => ((m i).normalize : Measure (ℝ≥0 × Set.Ioi (0 : ℝ)))
  let P := countablePoissonBlockProbability r ρ
  have hN : IsLaplacePRM countablePoissonBlockN P μ := by
    refine ⟨isProbabilityMeasure_countablePoissonBlockProbability r ρ, ?_⟩
    intro f hfm hpos hi
    have hint := ae_integrable_countablePoissonBlockN_of_partition μ B hB hd hu hf f hi hfm hpos
    refine ⟨hint, ?_, ?_⟩
    · apply (measurable_laplace_of_randomMeasure _ measurable_countablePoissonBlockN
        f hfm hpos).aemeasurable.congr
      filter_upwards [hint] with w hw
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos)
        hw.aestronglyMeasurable]
    · have hdef : Integrable (fun z => 1 - Real.exp (-f z)) μ := by
        refine hi.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos z))))]
        linarith only [Real.add_one_le_exp (-f z)]
      have hsum := hasSum_poissonBlock_laplace_defect_of_partition μ B hB hd hu hf f hfm hpos hdef
      rw [← hsum.tsum_eq]
      exact countablePoissonBlocks_laplace_of_ae_integrable r ρ f hfm.stronglyMeasurable
        hpos hint hsum.summable
  have htime := ae_countablePoissonBlock_times r ρ Prod.fst measurable_fst
    (fun i hi => finitePoissonIntensityBlock_normalize_timeSlice_zero (B i) (hf i) hi)
  obtain ⟨hfinite, hY⟩ := LISPowerLaw.Proofs.PoissonTime.isSubordinatorLM_of_isLaplacePRM
    hN measurable_countablePoissonBlockN.aemeasurable hν
  refine ⟨P, _, hY, hN, ?_⟩
  filter_upwards [htime, hfinite, hY.2.1] with w hw hfin hpath
  exact (pathJumpMeasure_eq_sum_dirac _ hw.1 hw.2 _ (countablePoissonBlockN_eq_sum_dirac w)
    _ hpath.2.1 hfin (fun _ => rfl)).symm

end LISPowerLaw.Proofs.Subordinator

end
