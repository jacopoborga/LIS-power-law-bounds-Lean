module

public import LISPowerLaw.Proofs.PoissonTime.PiSystemCompensation

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
theorem IsLaplacePRM.lintegral_predictable_of_measure_extension
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (G : (ℝ≥0 × E) × Measure (ℝ≥0 × E) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1}) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1})
        ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let τ := ℝ≥0 × E
  let α := τ × Measure τ
  letI : MeasurableSpace α := strictPastStepSigma E
  let ρ : Measure τ := lebesgueNNRealM.prod μ
  have hP : IsProbabilityMeasure P := hN.1
  letI : IsProbabilityMeasure P := hP
  obtain ⟨K, hKs, hKN⟩ := IsLaplacePRM.exists_ae_eq_sFiniteKernel hN hNm
  letI : IsSFiniteKernel K := hKs
  letI : SigmaFinite ρ := inferInstance
  let F : Ω × τ → α := fun p =>
    (p.2, (K p.1).restrict {w : τ | w.1 < p.2.1})
  have hF : @Measurable (Ω × τ) α _ (strictPastStepSigma E) F :=
    measurable_strictPastPair K K.measurable
  let J : Kernel Ω τ := Kernel.const Ω ρ
  letI : IsSFiniteKernel J := inferInstance
  let L : Measure α := Measure.map F (P ⊗ₘ K)
  let R : Measure α := Measure.map F (P ⊗ₘ J)
  have hpi : ∀ s ∈ generatePiSystem (strictPastStepGenerators (E := E)), L s = R s := by
    intro s hs
    have hsm : MeasurableSet[strictPastStepSigma E] s :=
      measurableSet_strictPastStepPiSystem s hs
    have hLK := lintegral_map_compProd (P := P) (K := K) (F := F) hF s hsm
    have hRJ := lintegral_map_compProd (P := P) (K := J) (F := F) hF s hsm
    have hleft :
        ∫⁻ ω, ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (F (ω, z)) ∂K ω ∂P =
          ∫⁻ ω, ∫⁻ z, s.indicator (fun p => (1 : ℝ≥0∞))
            (z, (N ω).restrict {w : τ | w.1 < z.1}) ∂N ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hKN] with ω hω
      rw [hω]
      apply lintegral_congr
      intro z
      simp [F, hω]
    have hright :
        ∫⁻ ω, ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (F (ω, z)) ∂ρ ∂P =
          ∫⁻ ω, ∫⁻ z, s.indicator (fun p => (1 : ℝ≥0∞))
            (z, (N ω).restrict {w : τ | w.1 < z.1}) ∂ρ ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hKN] with ω hω
      apply lintegral_congr
      intro z
      simp [F, hω]
    calc
      L s = ∫⁻ ω, ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (F (ω, z)) ∂K ω ∂P := hLK
      _ = ∫⁻ ω, ∫⁻ z, s.indicator (fun p => (1 : ℝ≥0∞))
          (z, (N ω).restrict {w : τ | w.1 < z.1}) ∂N ω ∂P := hleft
      _ = ∫⁻ ω, ∫⁻ z, s.indicator (fun p => (1 : ℝ≥0∞))
          (z, (N ω).restrict {w : τ | w.1 < z.1}) ∂ρ ∂P :=
        IsLaplacePRM.lintegral_predictable_strictPast_piSystem hN hNm s hs
          (fun _ => 1) measurable_const
      _ = ∫⁻ ω, ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (F (ω, z)) ∂ρ ∂P := hright.symm
      _ = R s := hRJ.symm
  let cover := ρ.toFiniteSpanningSetsIn
  have hTmem (n : ℕ) :
      Prod.fst ⁻¹' cover.set n ∈ generatePiSystem (strictPastStepGenerators (E := E)) := by
    apply subset_generatePiSystem_self
    simp only [strictPastStepGenerators, Set.mem_union]
    exact Or.inl ⟨cover.set n, cover.set_mem n, rfl⟩
  have hTmeas (n : ℕ) :
      MeasurableSet[strictPastStepSigma E] (Prod.fst ⁻¹' cover.set n) :=
    measurableSet_strictPastStepPiSystem _ (hTmem n)
  have hPre (n : ℕ) :
      F ⁻¹' (Prod.fst ⁻¹' cover.set n) = Set.univ ×ˢ cover.set n := by
    ext p
    simp [F]
  have hRcover (n : ℕ) : R (Prod.fst ⁻¹' cover.set n) = ρ (cover.set n) := by
    dsimp only [R]
    rw [Measure.map_apply hF (hTmeas n), hPre n,
      Measure.compProd_apply_prod MeasurableSet.univ (cover.set_mem n)]
    simp [J, Kernel.const_apply, MeasureTheory.measure_univ]
  have hLfinite : ∀ n,
      L (Prod.fst ⁻¹' cover.set n) ≠ ∞ := by
    intro n
    rw [hpi _ (hTmem n), hRcover]
    exact ne_of_lt (cover.finite n)
  have hLR : L = R := measure_eq_of_strictPastStepPiSystem L R hLfinite hpi
  let H : α → ℝ≥0∞ := fun p =>
    G (p.1, p.2.restrict {w : τ | w.1 < p.1.1})
  have hH : Measurable[strictPastStepSigma E] H := by
    simpa [H] using measurable_comp_strictPast_restriction_stepSigma hG
  have hpoint (ω : Ω) (z : τ) :
      H (F (ω, z)) = G (z, (K ω).restrict {w : τ | w.1 < z.1}) := by
    dsimp [H, F]
    have hPast : MeasurableSet {w : τ | w.1 < z.1} :=
      measurableSet_lt measurable_fst measurable_const
    rw [Measure.restrict_restrict hPast, Set.inter_self]
  have hleftTransfer :
      ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w : τ | w.1 < z.1}) ∂N ω ∂P =
        ∫⁻ ω, ∫⁻ z, H (F (ω, z)) ∂K ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hKN] with ω hω
    rw [← hω]
    apply lintegral_congr
    intro z
    exact (hpoint ω z).symm
  have hsourceL :
      ∫⁻ ω, ∫⁻ z, H (F (ω, z)) ∂K ω ∂P = ∫⁻ p, H p ∂L := by
    dsimp only [L]
    calc
      _ = ∫⁻ a, H (F a) ∂(P ⊗ₘ K) :=
        (Measure.lintegral_compProd (hH.comp hF)).symm
      _ = ∫⁻ p, H p ∂Measure.map F (P ⊗ₘ K) :=
        (MeasureTheory.lintegral_map hH hF).symm
  have hsourceR :
      ∫⁻ ω, ∫⁻ z, H (F (ω, z)) ∂ρ ∂P = ∫⁻ p, H p ∂R := by
    dsimp only [R]
    calc
      _ = ∫⁻ a, H (F a) ∂(P ⊗ₘ J) :=
        (Measure.lintegral_compProd (hH.comp hF)).symm
      _ = ∫⁻ p, H p ∂Measure.map F (P ⊗ₘ J) :=
        (MeasureTheory.lintegral_map hH hF).symm
  have hrightTransfer :
      ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w : τ | w.1 < z.1}) ∂ρ ∂P =
        ∫⁻ ω, ∫⁻ z, H (F (ω, z)) ∂ρ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hKN] with ω hω
    apply lintegral_congr
    intro z
    rw [hpoint, hω]
  calc
    _ = ∫⁻ ω, ∫⁻ z, H (F (ω, z)) ∂K ω ∂P := hleftTransfer
    _ = ∫⁻ p, H p ∂L := hsourceL
    _ = ∫⁻ p, H p ∂R := by rw [hLR]
    _ = ∫⁻ ω, ∫⁻ z, H (F (ω, z)) ∂ρ ∂P := hsourceR.symm
    _ = _ := hrightTransfer.symm

end LISPowerLaw.Proofs.PoissonTime

end
