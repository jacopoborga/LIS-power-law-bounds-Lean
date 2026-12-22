module

public import LISPowerLaw.Proofs.PoissonTime.PatternDecomposition
public import LISPowerLaw.Proofs.PoissonRM.ExponentialFormulaAux

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

theorem IsLaplacePRM.ae_measure_finite_on_intensity_cover
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {N : Ω → Measure α} (hN : IsLaplacePRM N P μ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (μ.toFiniteSpanningSetsIn.set n) ≠ ∞ := by
  rw [ae_all_iff]
  intro n
  exact LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.ae_measure_apply_ne_top_of_lt
    hN (μ.toFiniteSpanningSetsIn.set_mem n) (μ.toFiniteSpanningSetsIn.finite n)

theorem measurableSet_measure_finite_on_cover
    {Ω : Type*} [MeasurableSpace Ω]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {N : Ω → Measure α} (hNm : Measurable N) :
    MeasurableSet {ω | ∀ n, N ω (μ.toFiniteSpanningSetsIn.set n) ≠ ∞} := by
  rw [show {ω | ∀ n, N ω (μ.toFiniteSpanningSetsIn.set n) ≠ ∞} =
      ⋂ n, {ω | N ω (μ.toFiniteSpanningSetsIn.set n) ≠ ∞} by
    ext ω
    simp]
  apply MeasurableSet.iInter
  intro n
  have hEval : Measurable (fun ω => N ω (μ.toFiniteSpanningSetsIn.set n)) :=
    (Measure.measurable_coe (μ.toFiniteSpanningSetsIn.set_mem n)).comp hNm
  exact hEval (MeasurableSet.compl (measurableSet_singleton ∞))

theorem sigmaFinite_of_finite_on_reference_cover
    {α : Type*} [MeasurableSpace α]
    (ρ κ : Measure α) [SigmaFinite ρ]
    (hfin : ∀ n, κ (ρ.toFiniteSpanningSetsIn.set n) ≠ ∞) : SigmaFinite κ := by
  refine ⟨⟨{
    set := ρ.toFiniteSpanningSetsIn.set
    set_mem := fun _ => Set.mem_univ _
    finite := fun n => lt_top_iff_ne_top.mpr (hfin n)
    spanning := ρ.toFiniteSpanningSetsIn.spanning
  }⟩⟩

theorem finiteKernel_piecewise_restrict_of_bound
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (hC : MeasurableSet C)
    (A : Set Ω) (hA : MeasurableSet A) [DecidablePred (· ∈ A)]
    (b : ℝ≥0∞) (hb : b < ∞)
    (hbound : ∀ ω ∈ A, K ω C ≤ b) :
    IsFiniteKernel (Kernel.piecewise hA (K.restrict hC) 0) := by
  classical
  refine ⟨⟨b, hb, fun ω => ?_⟩⟩
  by_cases hω : ω ∈ A
  · simp only [Kernel.piecewise_apply', hω, ite_true]
    rw [Kernel.restrict_apply, Measure.restrict_apply' hC]
    simpa using hbound ω hω
  · simp only [Kernel.piecewise_apply', hω, ite_false, zero_apply]
    exact zero_le

theorem measurableSet_kernel_measure_le
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (hC : MeasurableSet C) (b : ℝ≥0∞) :
    MeasurableSet {ω | K ω C ≤ b} := by
  have hEval : Measurable (fun ω => K ω C) := Kernel.measurable_coe K hC
  exact hEval (measurableSet_le measurable_id measurable_const)

def kernelFiniteMassBand
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (n : ℕ) : Set Ω :=
  if n = 0 then {ω | K ω C ≤ 0}
  else {ω | K ω C ≤ (n : ℝ≥0∞)} \ {ω | K ω C ≤ (n : ℝ≥0∞) - 1}

theorem measurableSet_kernelFiniteMassBand
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (hC : MeasurableSet C) (n : ℕ) :
    MeasurableSet (kernelFiniteMassBand K C n) := by
  by_cases hn : n = 0
  · have hs : kernelFiniteMassBand K C n = {ω | K ω C ≤ (0 : ℝ≥0∞)} := by
      simp [kernelFiniteMassBand, hn]
    rw [hs]
    exact measurableSet_kernel_measure_le K C hC (0 : ℝ≥0∞)
  · have hs : kernelFiniteMassBand K C n =
        {ω | K ω C ≤ (n : ℝ≥0∞)} \ {ω | K ω C ≤ (n : ℝ≥0∞) - 1} := by
      simp [kernelFiniteMassBand, hn]
    rw [hs]
    exact (measurableSet_kernel_measure_le K C hC (n : ℝ≥0∞)).diff
      (measurableSet_kernel_measure_le K C hC ((n : ℝ≥0∞) - 1))

theorem kernel_measure_le_of_mem_finiteMassBand
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (n : ℕ) {ω : Ω}
    (hω : ω ∈ kernelFiniteMassBand K C n) : K ω C ≤ n := by
  by_cases hn : n = 0
  · simpa [kernelFiniteMassBand, hn] using hω
  · simp only [kernelFiniteMassBand, hn] at hω
    exact hω.1

theorem exists_kernelFiniteMassBand_of_ne_top
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) {ω : Ω} (hfinite : K ω C ≠ ∞) :
    ∃ n : ℕ, ω ∈ kernelFiniteMassBand K C n := by
  classical
  let x := K ω C
  have hexists : ∃ n : ℕ, x ≤ (n : ℝ≥0∞) := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (by simpa [x] using hfinite)
    exact ⟨n, le_of_lt hn⟩
  let n := Nat.find hexists
  have hnupper : x ≤ (n : ℝ≥0∞) := Nat.find_spec hexists
  by_cases hnzero : n = 0
  · refine ⟨n, ?_⟩
    have hzero : x ≤ (0 : ℝ≥0∞) := by simpa [hnzero] using hnupper
    simpa [kernelFiniteMassBand, hnzero, x] using hzero
  · have hnlower : ¬ x ≤ (n : ℝ≥0∞) - 1 := by
      intro h
      have h' : x ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
        simpa only [ENNReal.natCast_sub, Nat.cast_one] using h
      have hmin := Nat.find_min' hexists h'
      omega
    refine ⟨n, ?_⟩
    have hmem : ω ∈ {y : Ω | K y C ≤ (n : ℝ≥0∞)} \
        {y : Ω | K y C ≤ (n : ℝ≥0∞) - 1} := ⟨hnupper, hnlower⟩
    have hband : kernelFiniteMassBand K C n =
        {ω | K ω C ≤ (n : ℝ≥0∞)} \ {ω | K ω C ≤ (n : ℝ≥0∞) - 1} := by
      simp [kernelFiniteMassBand, hnzero]
    rw [hband]
    exact hmem

theorem disjoint_kernelFiniteMassBands
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (kernelFiniteMassBand K C n) (kernelFiniteMassBand K C m) := by
  apply Set.disjoint_left.mpr
  intro ω hn hm
  rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
  · have hmzero : m ≠ 0 := by omega
    have hband : kernelFiniteMassBand K C m =
        {y | K y C ≤ (m : ℝ≥0∞)} \ {y | K y C ≤ (m : ℝ≥0∞) - 1} := by
      simp [kernelFiniteMassBand, hmzero]
    rw [hband] at hm
    have hupper := kernel_measure_le_of_mem_finiteMassBand K C n hn
    have hprev : n ≤ m - 1 := by omega
    have hcast : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) - 1 := by
      have hcast' : (n : ℝ≥0∞) ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hprev
      simpa only [ENNReal.natCast_sub, Nat.cast_one] using hcast'
    exact hm.2 (hupper.trans hcast)
  · have hnzero : n ≠ 0 := by omega
    have hband : kernelFiniteMassBand K C n =
        {y | K y C ≤ (n : ℝ≥0∞)} \ {y | K y C ≤ (n : ℝ≥0∞) - 1} := by
      simp [kernelFiniteMassBand, hnzero]
    rw [hband] at hn
    have hupper := kernel_measure_le_of_mem_finiteMassBand K C m hm
    have hprev : m ≤ n - 1 := by omega
    have hcast : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞) - 1 := by
      have hcast' : (m : ℝ≥0∞) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hprev
      simpa only [ENNReal.natCast_sub, Nat.cast_one] using hcast'
    exact hn.2 (hupper.trans hcast)

noncomputable def kernelFiniteMassBandPiece
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (hC : MeasurableSet C) (n : ℕ) : Kernel Ω α := by
  classical
  exact Kernel.piecewise (measurableSet_kernelFiniteMassBand K C hC n)
    (K.restrict hC) 0

theorem isFiniteKernel_kernelFiniteMassBandPiece
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (hC : MeasurableSet C) (n : ℕ) :
    IsFiniteKernel (kernelFiniteMassBandPiece K C hC n) := by
  classical
  change IsFiniteKernel (Kernel.piecewise
    (measurableSet_kernelFiniteMassBand K C hC n) (K.restrict hC) 0)
  apply finiteKernel_piecewise_restrict_of_bound K C hC
    (kernelFiniteMassBand K C n) (measurableSet_kernelFiniteMassBand K C hC n)
    (n : ℝ≥0∞) (by simp)
  intro ω hω
  exact kernel_measure_le_of_mem_finiteMassBand K C n hω

theorem kernel_restrict_eq_sum_finiteMassBands
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : Set α) (hC : MeasurableSet C)
    (hfinite : ∀ ω, K ω C ≠ ∞) :
    K.restrict hC = Kernel.sum (fun n => kernelFiniteMassBandPiece K C hC n) := by
  classical
  ext ω s hs
  obtain ⟨k, hk⟩ := exists_kernelFiniteMassBand_of_ne_top K C (hfinite ω)
  rw [Kernel.restrict_apply, Kernel.sum_apply' _ ω hs]
  rw [tsum_eq_single k]
  · have hk' : ω ∈ kernelFiniteMassBand K C k := hk
    have hpiece : kernelFiniteMassBandPiece K C hC k ω s = (K ω).restrict C s := by
      rw [kernelFiniteMassBandPiece, Kernel.piecewise_apply']
      simp only [hk', ite_true]
      rw [Kernel.restrict_apply]
    exact hpiece.symm
  · intro n hnk
    have hnot : ω ∉ kernelFiniteMassBand K C n := by
      intro hn
      have hdisj := disjoint_kernelFiniteMassBands K C hnk
      exact (Set.disjoint_left.mp hdisj) hn hk
    rw [kernelFiniteMassBandPiece, Kernel.piecewise_apply']
    simp only [hnot, ite_false, zero_apply]

theorem kernel_eq_sum_restrict_disjointed_cover
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : ℕ → Set α)
    (hC : ∀ n, MeasurableSet (C n)) (hcover : ⋃ n, C n = Set.univ) :
    K = Kernel.sum (fun n => K.restrict (MeasurableSet.disjointed hC n)) := by
  classical
  ext ω s hs
  have hsum : Measure.sum (fun n => (K ω).restrict (disjointed C n)) = K ω := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed C) (MeasurableSet.disjointed hC)]
    rw [iUnion_disjointed, hcover, Measure.restrict_univ]
  rw [Kernel.sum_apply' _ ω hs, ← Measure.sum_apply _ hs, ← hsum]
  simp only [Kernel.restrict_apply]

theorem isSFiniteKernel_of_finite_on_cover
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (K : Kernel Ω α) (C : ℕ → Set α)
    (hC : ∀ n, MeasurableSet (C n)) (hcover : ⋃ n, C n = Set.univ)
    (hfinite : ∀ ω n, K ω (C n) ≠ ∞) : IsSFiniteKernel K := by
  classical
  have hinner (n : ℕ) : K.restrict (MeasurableSet.disjointed hC n) =
      Kernel.sum (fun k => kernelFiniteMassBandPiece K (disjointed C n)
        (MeasurableSet.disjointed hC n) k) := by
    apply kernel_restrict_eq_sum_finiteMassBands
    intro ω
    apply ne_of_lt
    exact (measure_mono (disjointed_subset C n)).trans_lt
      (lt_top_iff_ne_top.mpr (hfinite ω n))
  have hinnerS (n : ℕ) :
      IsSFiniteKernel (K.restrict (MeasurableSet.disjointed hC n)) := by
    rw [hinner n]
    exact Kernel.isSFiniteKernel_sum_of_denumerable fun k =>
      @Kernel.IsFiniteKernel.isSFiniteKernel Ω α _ _ _
        (isFiniteKernel_kernelFiniteMassBandPiece K
          (disjointed C n) (MeasurableSet.disjointed hC n) k)
  have houterS : IsSFiniteKernel (Kernel.sum fun n => K.restrict
      (MeasurableSet.disjointed hC n)) :=
    Kernel.isSFiniteKernel_sum_of_denumerable hinnerS
  rw [kernel_eq_sum_restrict_disjointed_cover K C hC hcover]
  exact houterS

theorem lintegral_map_compProd
    {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [SFinite P] (K : Kernel Ω β) [IsSFiniteKernel K]
    (F : Ω × β → γ) (hF : Measurable F) (s : Set γ) (hs : MeasurableSet s) :
    (Measure.map F (P ⊗ₘ K)) s =
      ∫⁻ ω, ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (F (ω, z)) ∂K ω ∂P := by
  rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs)]
  apply lintegral_congr
  intro ω
  rw [← lintegral_indicator_one ((hF hs).preimage (measurable_prodMk_left :
    Measurable fun z : β => (ω, z)))]
  apply lintegral_congr
  intro z
  rfl
theorem IsLaplacePRM.exists_ae_eq_sFiniteKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {N : Ω → Measure α} (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P) :
    ∃ κ : Kernel Ω α, IsSFiniteKernel κ ∧ κ =ᵐ[P] N := by
  classical
  let N0 : Ω → Measure α := hNm.mk N
  have hN0m : Measurable N0 := hNm.measurable_mk
  let cover := μ.toFiniteSpanningSetsIn
  let Good : Set Ω := {ω | ∀ n, N0 ω (cover.set n) ≠ ∞}
  have hGood : MeasurableSet Good := by
    simpa [Good, N0, cover] using measurableSet_measure_finite_on_cover hN0m
  let κ : Kernel Ω α := ⟨fun ω => if ω ∈ Good then N0 ω else 0, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hEq : (fun ω => (if ω ∈ Good then N0 ω else 0) s) =
        fun ω => if ω ∈ Good then N0 ω s else 0 := by
      funext ω
      split_ifs <;> rfl
    have hEval : Measurable (fun ω => if ω ∈ Good then N0 ω s else 0) :=
      Measurable.ite hGood ((Measure.measurable_coe hs).comp hN0m) measurable_const
    rw [hEq]
    exact hEval⟩
  have hfinite : ∀ ω n, κ ω (cover.set n) ≠ ∞ := by
    dsimp [κ]
    intro ω n
    by_cases hω : ω ∈ Good
    · simp only [hω, ite_true]
      exact hω n
    · simp [hω]
  have hκs : IsSFiniteKernel κ :=
    isSFiniteKernel_of_finite_on_cover κ cover.set cover.set_mem cover.spanning hfinite
  have hgood : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [hNm.ae_eq_mk,
      IsLaplacePRM.ae_measure_finite_on_intensity_cover hN] with ω hEq hfin
    intro n
    change (AEMeasurable.mk N hNm ω) (cover.set n) ≠ ∞
    rw [← hEq]
    exact hfin n
  have hEq : κ =ᵐ[P] N := by
    filter_upwards [hgood, hNm.ae_eq_mk] with ω hω heq
    calc
      κ ω = N0 ω := by simp [κ, hω]
      _ = N ω := heq.symm
  exact ⟨κ, hκs, hEq⟩

theorem IsLaplacePRM.lintegral_predictable_strictPast_piSystem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (s : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)))
    (hs : s ∈ generatePiSystem (strictPastStepGenerators (E := E)))
    (qmark : ℝ≥0 × E → ℝ≥0∞) (hqmark : Measurable qmark) :
    ∫⁻ ω, ∫⁻ z, s.indicator (fun p => qmark p.1)
      (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, s.indicator (fun p => qmark p.1)
      (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1})
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  obtain ⟨T, hT, hInter⟩ := strictPastStepPiSystem_eq_finite_intersection s hs
  let τ := ℝ≥0 × E
  let α := τ × Measure τ
  let TimeData := {C : Set τ // MeasurableSet C}
  let AData := {A : Set τ // MeasurableSet A}
  let BData := {B : Set ℝ≥0∞ // MeasurableSet B}
  let CountData := ℚ × AData × BData
  let Data := TimeData ⊕ CountData
  let represents : Set α → Data → Prop := fun u d =>
    match d with
    | Sum.inl c => u = Prod.fst ⁻¹' c.1
    | Sum.inr c => u = {p | (if (c.1 : ℝ) < (p.1.1 : ℝ) then
        p.2 (c.2.1.1 ∩ {w : τ | (w.1 : ℝ) ≤ (c.1 : ℝ)}) else 0) ∈ c.2.2.1}
  have hdata (t : {u : Set α // u ∈ T}) : ∃ d : Data, represents t.1 d := by
    have hmem : t.1 ∈ strictPastStepGenerators (E := E) := hT t.2
    simp only [strictPastStepGenerators, Set.mem_union] at hmem
    rcases hmem with ⟨C, hC, hEq⟩ | ⟨q, A, hA, B, hB, hEq⟩
    · refine ⟨Sum.inl ⟨C, hC⟩, ?_⟩
      simpa only [represents] using hEq
    · refine ⟨Sum.inr (q, ⟨A, hA⟩, ⟨B, hB⟩), ?_⟩
      simpa only [represents] using hEq
  let d : {u : Set α // u ∈ T} → Data := fun t => Classical.choose (hdata t)
  have hd (t : {u : Set α // u ∈ T}) : represents t.1 (d t) := Classical.choose_spec (hdata t)
  let timeSet (t : {u : Set α // u ∈ T}) : Set τ :=
    match d t with
    | Sum.inl c => c.1
    | Sum.inr _ => Set.univ
  let q (t : {u : Set α // u ∈ T}) : ℚ :=
    match d t with
    | Sum.inl _ => 0
    | Sum.inr c => c.1
  let A (t : {u : Set α // u ∈ T}) : Set τ :=
    match d t with
    | Sum.inl _ => ∅
    | Sum.inr c => c.2.1.1
  let B (t : {u : Set α // u ∈ T}) : Set ℝ≥0∞ :=
    match d t with
    | Sum.inl _ => Set.univ
    | Sum.inr c => c.2.2.1
  have htime (t : {u : Set α // u ∈ T}) : MeasurableSet (timeSet t) := by
    cases hdt : d t with
    | inl c => simpa [timeSet, hdt] using c.2
    | inr _ => simp [timeSet, hdt]
  have hAm (t : {u : Set α // u ∈ T}) : MeasurableSet (A t) := by
    cases hdt : d t with
    | inl _ => simp [A, hdt]
    | inr c => simpa [A, hdt] using c.2.1.property
  have hBm (t : {u : Set α // u ∈ T}) : MeasurableSet (B t) := by
    cases hdt : d t with
    | inl _ => simp [B, hdt]
    | inr c => simpa [B, hdt] using c.2.2.property
  have hgen (t : {u : Set α // u ∈ T}) :
      t.1 = Prod.fst ⁻¹' timeSet t ∩ {p : α | (if (q t : ℝ) < (p.1.1 : ℝ) then
        p.2 (A t ∩ {w : τ | (w.1 : ℝ) ≤ (q t : ℝ)}) else 0) ∈ B t} := by
    cases hdt : d t with
    | inl c =>
        have hrep := hd t
        simp only [represents, hdt] at hrep
        rw [hrep]
        simp only [timeSet, q, A, B, hdt]
        ext p
        constructor
        · intro hp
          exact ⟨hp, trivial⟩
        · intro hp
          exact hp.1
    | inr c =>
        have hrep := hd t
        simp only [represents, hdt] at hrep
        rw [hrep]
        ext p
        simp [timeSet, q, A, B, hdt]
  let C : Set τ := ⋂ t : {u : Set α // u ∈ T}, timeSet t
  have hC : MeasurableSet C := MeasurableSet.iInter htime
  have hset : s = {p : α | p.1 ∈ C ∧ ∀ t ∈ (Finset.univ : Finset {u : Set α // u ∈ T}),
      (if (q t : ℝ) < (p.1.1 : ℝ) then
        p.2 (A t ∩ {w : τ | (w.1 : ℝ) ≤ (q t : ℝ)}) else 0) ∈ B t} := by
    rw [hInter]
    ext p
    simp only [Set.mem_iInter, C]
    constructor
    · intro hp
      constructor
      · intro t
        have ht := hp t.1 t.2
        have hmemEq := congrArg (fun u : Set α => p ∈ u) (hgen ⟨t.1, t.2⟩)
        exact hmemEq.mp ht |>.1
      · intro t ht
        have ht' := hp t.1 t.2
        have hmemEq := congrArg (fun u : Set α => p ∈ u) (hgen ⟨t.1, t.2⟩)
        exact (hmemEq.mp ht').2
    · rintro ⟨hc, hn⟩ t ht
      have hmemEq := congrArg (fun u : Set α => p ∈ u) (hgen ⟨t, ht⟩)
      exact hmemEq.symm.mp ⟨hc ⟨t, ht⟩, hn ⟨t, ht⟩ (Finset.mem_univ _)⟩
  have hcomp := IsLaplacePRM.lintegral_predictable_strictPast_count_intersection
    hN hNm (Finset.univ : Finset {u : Set α // u ∈ T}) q A hAm B hBm C hC qmark hqmark
  rw [hset]
  exact hcomp

theorem measurable_strictPastPair
    {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [MeasurableSpace E]
    (N : Ω → Measure (ℝ≥0 × E)) (hNm : Measurable N) :
    @Measurable (Ω × (ℝ≥0 × E)) ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) _
      (strictPastStepSigma E) (fun p =>
        (p.2, (N p.1).restrict {w : ℝ≥0 × E | w.1 < p.2.1})) := by
  classical
  let τ := ℝ≥0 × E
  let α := τ × Measure τ
  let F : Ω × τ → α := fun p =>
    (p.2, (N p.1).restrict {w : τ | w.1 < p.2.1})
  apply measurable_generateFrom
  intro s hs
  change (∃ C : Set τ, MeasurableSet C ∧ s = Prod.fst ⁻¹' C) ∨
    (∃ (q : ℚ) (A : Set τ), MeasurableSet A ∧ ∃ (B : Set ℝ≥0∞),
      MeasurableSet B ∧ s = {p : α | (if (q : ℝ) < (p.1.1 : ℝ) then
        p.2 (A ∩ {w : τ | (w.1 : ℝ) ≤ (q : ℝ)}) else 0) ∈ B}) at hs
  rcases hs with hsTime | hsCount
  · rcases hsTime with ⟨C, hC, heq⟩
    rw [heq]
    exact hC.preimage measurable_snd
  · rcases hsCount with ⟨q, A, hA, B, hB, heq⟩
    rw [heq]
    let S : Set τ := A ∩ {w : τ | (w.1 : ℝ) ≤ (q : ℝ)}
    have hS : MeasurableSet S := hA.inter (measurableSet_le
      (measurable_coe_nnreal_real.comp measurable_fst) measurable_const)
    have htime : Measurable (fun p : Ω × τ => (p.2.1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_snd)
    have hcount : Measurable (fun p : Ω × τ => (N p.1) S) := by
      exact (Measure.measurable_coe hS).comp (hNm.comp measurable_fst)
    have hval : ∀ p : Ω × τ,
        (if (q : ℝ) < (p.2.1 : ℝ) then
          (F p).2 (A ∩ {w : τ | (w.1 : ℝ) ≤ (q : ℝ)}) else 0) =
          (if (q : ℝ) < (p.2.1 : ℝ) then (N p.1) S else 0) := by
      intro p
      by_cases hp : (q : ℝ) < (p.2.1 : ℝ)
      · simp [hp]
        have hPast : MeasurableSet {w : τ | w.1 < p.2.1} :=
          measurableSet_lt measurable_fst measurable_const
        rw [Measure.restrict_apply' hPast]
        have hset : S ∩ {w : τ | w.1 < p.2.1} = S := by
          apply Set.inter_eq_left.mpr
          intro w hw
          exact lt_of_le_of_lt (by exact_mod_cast hw.2) hp
        rw [hset]
      · simp [hp]
    have hif : Measurable (fun p : Ω × τ =>
        if (q : ℝ) < (p.2.1 : ℝ) then (N p.1) S else 0) := by
      exact Measurable.ite (measurableSet_lt measurable_const htime) hcount measurable_const
    rw [show F ⁻¹' {p : α | (if (q : ℝ) < (p.1.1 : ℝ) then
        p.2 (A ∩ {w : τ | (w.1 : ℝ) ≤ (q : ℝ)}) else 0) ∈ B} =
        (fun p : Ω × τ => if (q : ℝ) < (p.2.1 : ℝ) then (N p.1) S else 0) ⁻¹' B by
      ext p
      change ((if (q : ℝ) < (p.2.1 : ℝ) then
        (F p).2 (A ∩ {w : τ | (w.1 : ℝ) ≤ (q : ℝ)}) else 0) ∈ B) ↔ _
      exact Iff.of_eq (congrArg (fun x : ℝ≥0∞ => x ∈ B) (hval p))]
    exact hB.preimage hif
theorem measure_eq_of_strictPastStepPiSystem
    {E : Type*} [MeasurableSpace E]
    {μ : Measure (ℝ≥0 × E)} [SigmaFinite μ]
    (m n : @Measure ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) (strictPastStepSigma E))
    (hm : ∀ k, m (Prod.fst ⁻¹' (μ.toFiniteSpanningSetsIn.set k)) ≠ ∞)
    (heq : ∀ s ∈ generatePiSystem (strictPastStepGenerators (E := E)), m s = n s) :
    m = n := by
  classical
  let τ := ℝ≥0 × E
  let α := τ × Measure τ
  let cover := μ.toFiniteSpanningSetsIn
  let T : Set (Set α) := Set.range (fun k : ℕ => Prod.fst ⁻¹' cover.set k)
  have hTsub : T ⊆ generatePiSystem (strictPastStepGenerators (E := E)) := by
    rintro _ ⟨k, rfl⟩
    apply subset_generatePiSystem_self
    simp only [strictPastStepGenerators, Set.mem_union]
    exact Or.inl ⟨cover.set k, cover.set_mem k, rfl⟩
  have hUnion : ⋃₀ T = Set.univ := by
    rw [show (⋃₀ T) = ⋃ k : ℕ, Prod.fst ⁻¹' cover.set k by
      ext x
      simp [T]]
    ext p
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hp : p.1 ∈ ⋃ k : ℕ, cover.set k := by
      rw [cover.spanning]
      simp
    exact Set.mem_iUnion.mp hp
  apply Measure.ext_of_generateFrom_of_cover_subset
    (strictPastStepSigma_eq_generateFrom_piSystem (E := E))
    (isPiSystem_strictPastStepPiSystem (E := E)) hTsub
    (Set.countable_range (fun k : ℕ => Prod.fst ⁻¹' cover.set k)) hUnion ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact hm k
  · exact heq

end LISPowerLaw.Proofs.PoissonTime

end
