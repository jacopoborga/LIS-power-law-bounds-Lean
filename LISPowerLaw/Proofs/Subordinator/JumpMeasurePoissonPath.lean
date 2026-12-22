module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureSkeletonMeasure
public import LISPowerLaw.Proofs.PoissonTime.Slab
public import LISPowerLaw.Proofs.PoissonTime.VectorStationarity
public import LISPowerLaw.Proofs.PoissonRM.Construction

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal
/-- Two independent samples from a measure with diffuse time marginal almost surely have
different times. -/
theorem measure_prod_eq_time_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (time : α → ℝ≥0) (htime : Measurable time)
    (hnull : ∀ t, μ {a | time a = t} = 0) :
    μ.prod μ {p : α × α | time p.1 = time p.2} = 0 := by
  let D : Set (α × α) := {p | time p.1 = time p.2}
  have hD : MeasurableSet D := by
    change MeasurableSet {p : α × α | time p.1 = time p.2}
    exact measurableSet_eq_fun (htime.comp measurable_fst) (htime.comp measurable_snd)
  rw [Measure.measure_prod_null hD]
  apply Filter.Eventually.of_forall
  intro a
  change μ (Prod.mk a ⁻¹' D) = 0
  have hsection : Prod.mk a ⁻¹' D = {b | time b = time a} := by
    ext b
    simp [D, eq_comm]
  rw [hsection]
  exact hnull (time a)

/-- Samples from two possibly different laws have unequal times almost surely if the second
law has diffuse time marginal. -/
theorem measure_prod_eq_time_zero_of_right_diffuse {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SFinite μ] [SFinite ν] (time : α → ℝ≥0) (htime : Measurable time)
    (hnull : ∀ t, ν {a | time a = t} = 0) :
    μ.prod ν {p : α × α | time p.1 = time p.2} = 0 := by
  let D : Set (α × α) := {p | time p.1 = time p.2}
  have hD : MeasurableSet D := by
    change MeasurableSet {p : α × α | time p.1 = time p.2}
    exact measurableSet_eq_fun (htime.comp measurable_fst) (htime.comp measurable_snd)
  rw [Measure.measure_prod_null hD]
  apply Filter.Eventually.of_forall
  intro a
  change ν (Prod.mk a ⁻¹' D) = 0
  have hsection : Prod.mk a ⁻¹' D = {b | time b = time a} := by
    ext b
    simp [D, eq_comm]
  rw [hsection]
  exact hnull (time a)

/-- The Lévy intensity `dt × ν` has no mass on any deterministic time slice. -/
theorem poissonIntensity_timeSlice_zero {ν : Measure (Set.Ioi (0 : ℝ))} [SFinite ν]
    (t : ℝ≥0) :
    (lebesgueNNRealM.prod ν)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = t} = 0 := by
  have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = t} = ({t} : Set ℝ≥0) ×ˢ Set.univ := by
    ext z
    simp
  rw [hset, Measure.prod_prod,
    LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_singleton_zero]
  simp
/-- An iid countable sample from a law with diffuse time marginal has pairwise distinct times
almost surely. -/
theorem ae_infinitePi_pairwise_time_injective {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (time : α → ℝ≥0)
    (htime : Measurable time) (hnull : ∀ t, μ {a | time a = t} = 0) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ),
      Function.Injective (fun i : ℕ => time (x i)) := by
  have hpair : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∀ i j, i ≠ j → time (x i) ≠ time (x j) := by
    apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro j
    by_cases hij : i = j
    · subst j
      filter_upwards [] with x hneq
      exact (hneq rfl).elim
    · have hmap : (Measure.infinitePi (fun _ : ℕ => μ)).map
          (fun x : ℕ → α => (x i, x j)) = μ.prod μ :=
        Measure.infinitePi_map_eval_prod (hij := hij)
      have hD : MeasurableSet {p : α × α | time p.1 = time p.2} :=
        measurableSet_eq_fun (htime.comp measurable_fst) (htime.comp measurable_snd)
      have hzero := measure_prod_eq_time_zero μ time htime hnull
      let f : (ℕ → α) → α × α := fun x => (x i, x j)
      let D : Set (α × α) := {p | time p.1 = time p.2}
      have hset : f ⁻¹' D = {x : ℕ → α | time (x i) = time (x j)} := by
        ext x
        rfl
      have hpre : (Measure.infinitePi (fun _ : ℕ => μ))
          {x : ℕ → α | time (x i) = time (x j)} = 0 := by
        calc
          _ = (Measure.infinitePi (fun _ : ℕ => μ)) (f ⁻¹' D) := by rw [hset]
          _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map f) D :=
            (Measure.map_apply (by fun_prop) (by simpa [D] using hD)).symm
          _ = 0 := by
            rw [show f = (fun x : ℕ → α => (x i, x j)) by rfl, hmap]
            simpa [D] using hzero
      have hnot : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ),
          x ∉ {x : ℕ → α | time (x i) = time (x j)} :=
        measure_eq_zero_iff_ae_notMem.1 hpre
      filter_upwards [hnot] with x hx
      intro _
      exact hx
  filter_upwards [hpair] with x hx
  intro i j heq
  by_contra hne
  exact (hx i j hne) heq
/-- The atoms selected by a finite Poisson block have distinct times almost surely when the
sampling law has diffuse time marginal. -/
theorem finitePoissonBlock_ae_time_injective {α : Type*} [MeasurableSpace α]
    (r : ℝ≥0) (μ : Measure α) [IsProbabilityMeasure μ] (time : α → ℝ≥0)
    (htime : Measurable time) (hnull : ∀ t, μ {a | time a = t} = 0) :
    ∀ᵐ ω ∂LISPowerLaw.Proofs.PoissonRM.finitePoissonBlockProbability r μ,
      Function.Injective (fun i : Fin ω.2 => time (ω.1 i)) := by
  let good : Set (ℕ → α) := {x | Function.Injective (fun i => time (x i))}
  have hgood : MeasurableSet good := by
    rw [show good = ⋂ i : ℕ, ⋂ j : ℕ,
      ⋂ (_ : i ≠ j), {x : ℕ → α | time (x i) ≠ time (x j)} by
        ext x
        simp only [good, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hinj i j hij
          by_contra htime
          exact hij (hinj htime)
        · intro h i j heq
          by_contra hne
          exact (h i j hne) heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    refine MeasurableSet.iInter fun hij => ?_
    exact (measurableSet_eq_fun
      (htime.comp (measurable_pi_apply i)) (htime.comp (measurable_pi_apply j))).compl
  have hgood_ae : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ), x ∈ good := by
    exact ae_infinitePi_pairwise_time_injective μ time htime hnull
  have hfst :
      (LISPowerLaw.Proofs.PoissonRM.finitePoissonBlockProbability r μ).map
        (fun ω : (ℕ → α) × ℕ => ω.1) = Measure.infinitePi (fun _ : ℕ => μ) := by
    rw [LISPowerLaw.Proofs.PoissonRM.finitePoissonBlockProbability,
      Measure.map_fst_prod]
    simp
  have hsample : ∀ᵐ ω ∂LISPowerLaw.Proofs.PoissonRM.finitePoissonBlockProbability r μ,
      ω.1 ∈ good := by
    have hgood' : ∀ᵐ x ∂(LISPowerLaw.Proofs.PoissonRM.finitePoissonBlockProbability r μ).map
        (fun ω : (ℕ → α) × ℕ => ω.1), x ∈ good := by
      rw [hfst]
      exact hgood_ae
    exact (ae_map_iff (by fun_prop) hgood).1 hgood'
  filter_upwards [hsample] with ω hω
  intro i j hij
  apply Fin.ext
  exact hω hij
/-- A positive-mass finite measure whose mass on a measurable set is zero has normalized mass
zero on that set. -/
theorem FiniteMeasure.normalize_apply_eq_zero_of_apply_eq_zero
    {α : Type*} [MeasurableSpace α] [Nonempty α] (m : FiniteMeasure α)
    (s : Set α) (_hs : MeasurableSet s) (hzero : (m : Measure α) s = 0)
    (hmass : 0 < m.mass) : (m.normalize : Measure α) s = 0 := by
  have hmne : m ≠ 0 := by
    intro hm
    simp [hm] at hmass
  have hnorm := m.toMeasure_normalize_eq_of_ne_zero hmne
  have hval := congrArg (fun ρ : Measure α => ρ s) hnorm
  rw [hval]
  simp [hzero]

/-- Restricting a diffuse time intensity to a finite block and normalizing it preserves diffuse
time marginals whenever the block has positive mass. -/
theorem finiteMeasure_restrictBlock_normalize_timeSlice_zero
    {α : Type*} [MeasurableSpace α] [Nonempty α] (μ : Measure α) (B : Set α)
    (hfinite : μ B < ⊤) (time : α → ℝ≥0) (htime : Measurable time)
    (hnull : ∀ t, μ {a | time a = t} = 0) (t : ℝ≥0)
    (hmass : 0 <
      (LISPowerLaw.Proofs.PoissonRM.finiteMeasure_restrictBlock μ B hfinite).mass) :
    ((LISPowerLaw.Proofs.PoissonRM.finiteMeasure_restrictBlock μ B hfinite).normalize :
      Measure α)
      {a | time a = t} = 0 := by
  let m := LISPowerLaw.Proofs.PoissonRM.finiteMeasure_restrictBlock μ B hfinite
  have hset : MeasurableSet {a : α | time a = t} :=
    measurableSet_eq_fun htime measurable_const
  have hzero : (m : Measure α) {a | time a = t} = 0 := by
    change μ.restrict B {a | time a = t} = 0
    rw [Measure.restrict_apply hset]
    have hle : μ ({a | time a = t} ∩ B) ≤ μ {a | time a = t} :=
      measure_mono Set.inter_subset_left
    exact le_antisymm (hle.trans_eq (hnull t)) bot_le
  exact FiniteMeasure.normalize_apply_eq_zero_of_apply_eq_zero m _ hset hzero hmass

/-- Every positive-mass finite block in the Lévy intensity has a normalized sampling law with
diffuse time marginal. -/
theorem finitePoissonIntensityBlock_normalize_timeSlice_zero
    {ν : Measure (Set.Ioi (0 : ℝ))} [SFinite ν]
    (B : Set (ℝ≥0 × Set.Ioi (0 : ℝ)))
    (hfinite : (LISPowerLaw.Proofs.P2Mirror.lebesgueNNRealM).prod ν B < ⊤)
    (hmass : 0 < (LISPowerLaw.Proofs.PoissonRM.finiteMeasure_restrictBlock
      ((LISPowerLaw.Proofs.P2Mirror.lebesgueNNRealM).prod ν) B hfinite).mass)
    (t : ℝ≥0) :
    (((LISPowerLaw.Proofs.PoissonRM.finiteMeasure_restrictBlock
      ((LISPowerLaw.Proofs.P2Mirror.lebesgueNNRealM).prod ν) B hfinite).normalize :
        Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) {z | z.1 = t}) = 0 := by
  exact finiteMeasure_restrictBlock_normalize_timeSlice_zero
    ((LISPowerLaw.Proofs.P2Mirror.lebesgueNNRealM).prod ν) B hfinite Prod.fst
    measurable_fst (poissonIntensity_timeSlice_zero (ν := ν)) t hmass
end LISPowerLaw.Proofs.Subordinator

end
