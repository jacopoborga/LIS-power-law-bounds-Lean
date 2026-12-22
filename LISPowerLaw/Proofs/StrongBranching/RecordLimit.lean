module

public import LISPowerLaw.Proofs.StrongBranching.DyadicLaw
public import LISPowerLaw.Proofs.StrongBranching.LimitLaw

/-! Recover the joint signed law by first determining the law of each unsigned path.
A probe that is active in the limit persists. Equality of the unsigned laws then rules
out extra active probes in measure, hence almost surely along one subsequence. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A measurable encoding permits bounded continuous tests on a metrizable space.
It suffices for decoding to be exact on the realized records. -/
theorem lintegral_of_encoded_limit {R E : Type*} [MeasurableSpace R] [MeasurableSpace E]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hμ : μ Set.univ ≠ 0)
    {B : ℕ → Set Ω} (hB : ∀ n, NullMeasurableSet (B n) μ)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n)
    {X : ℕ → Ω → R} (hm : ∀ n, AEMeasurable (X n) μ) (ν : Measure R)
    (hlaw : ∀ n (g : R → ℝ≥0∞), Measurable g →
      ∫⁻ x in B n, g (X n x) ∂μ = μ (B n) * ∫⁻ z, g z ∂ν)
    (q : R → E) (d : E → R) (hq : Measurable q) (hd : Measurable d)
    (y : Ω → R) (hx : ∀ n x, d (q (X n x)) = X n x) (hy : ∀ x, d (q (y x)) = y x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => q (X n x)) atTop (𝓝 (q (y x))))
    (φ : R → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (y x) ∂μ = μ Set.univ * ∫⁻ z, φ z ∂ν := by
  have hproj (n : ℕ) (g : E → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ x in B n, g (q (X n x)) ∂μ = μ (B n) * ∫⁻ z, g z ∂ν.map q := by
    rw [lintegral_map hg hq]
    exact hlaw n (g ∘ q) (hg.comp hq)
  have ht := lintegral_limit_law hμ hB hcover (fun n => hq.comp_aemeasurable (hm n))
    (y := q ∘ y) hl (ν.map q) hproj (φ ∘ d) (hφ.comp hd)
  simp only [Function.comp_apply, hy] at ht
  rw [ht]
  obtain ⟨n, hn⟩ := ((tendsto_exhausting_mass hB hcover).eventually
    (lt_mem_nhds (pos_iff_ne_zero.mpr hμ))).exists
  apply congrArg (μ Set.univ * ·)
  apply (ENNReal.mul_right_inj hn.ne' (measure_ne_top _ _)).mp
  rw [← hproj n (fun z => φ (d z)) (hφ.comp hd), ← hlaw n _ hφ]
  simp only [hx]

/-- Joint convergence of the signed records. The hypothesis on the reference law is
applied only to dyadic heights, where it follows from deterministic branching. -/
theorem lintegral_dyadic_record_limit {k : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → Branching.Marks) (U : Fin k → Ω → I)
    (J : Finset (Fin k)) (h : Ω → ℝ)
    (hμ : μ Set.univ ≠ 0)
    (hr : ∀ᵐ x ∂μ, Regularity.HasStrictDistinctInteriorLocalMinima (e x))
    (hgood : ∀ᵐ x ∂μ, 0 ≤ h x ∧ ∀ i : J,
      sInf (taggedCell (e x) (U i x) (h x)) < sSup (taggedCell (e x) (U i x) (h x)))
    {B : ℕ → Set Ω} (hB : ∀ n, NullMeasurableSet (B n) μ)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n)
    (hm : ∀ n, AEMeasurable
      (fun x => sampleRecords e s U J x (dyadicCeiling (h x) n)) μ)
    (ν : Measure (J → Record))
    (hlaw : ∀ n (g : (J → Record) → ℝ≥0∞), Measurable g →
      ∫⁻ x in B n, g (sampleRecords e s U J x (dyadicCeiling (h x) n)) ∂μ =
        μ (B n) * ∫⁻ z, g z ∂ν)
    (φ : (J → Record) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (sampleRecords e s U J x (h x)) ∂μ = μ Set.univ * ∫⁻ z, φ z ∂ν := by
  let X := fun n x => sampleRecords e s U J x (dyadicCeiling (h x) n)
  let y := fun x => sampleRecords e s U J x (h x)
  let path := fun (i : J) (z : J → Record) => readPath (z i).1.1
  let D := fun (a : J × ℕ) n =>
    (B n ∩ (path a.1 ∘ X n) ⁻¹' activeProbe a.2) \ (path a.1 ∘ y) ⁻¹' activeProbe a.2
  have hD (a : J × ℕ) : Tendsto (fun n => μ (D a n)) atTop (𝓝 0) := by
    obtain ⟨i, j⟩ := a
    have hp : Measurable (path i) := measurable_readPath.comp (measurable_pi_apply i).fst.fst
    have ht : ∀ᵐ x ∂μ, Tendsto (fun n => path i (X n x)) atTop (𝓝 (path i (y x))) := by
      filter_upwards [hgood] with x hx
      exact tendsto_child_path (e x) (s x) (U i x) (h x) hx.1 (hx.2 i)
    refine tendsto_spurious_preimage hμ hB hcover
      (fun n => hp.comp_aemeasurable (hm n)) (y := path i ∘ y) ht (ν.map (path i))
      ?_ (measurableSet_activeProbe j) ?_
    · intro n g hg
      rw [lintegral_map hg hp]
      exact hlaw n (g ∘ path i) (hg.comp hp)
    · filter_upwards [hr, hgood] with x hxr hx
      exact eventually_activeProbe (e x) (s x) (U i x) (h x) hx.1 hxr (hx.2 i) j
  obtain ⟨u, hu, herr⟩ := exists_subseq_ae_avoid D hD
  let q := fun (z : J → Record) (i : J) => encodeRecord (z i)
  let d := fun (z : J → PathRecord) (i : J) => decodeRecord (z i)
  have hq : Measurable q := measurable_pi_iff.mpr fun i =>
    measurable_encodeRecord.comp (measurable_pi_apply i)
  have hd : Measurable d := measurable_pi_iff.mpr fun i =>
    measurable_decodeRecord.comp (measurable_pi_apply i)
  have hcover' : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B (u n) :=
    hcover.mono fun _ hx => hu.eventually hx
  have hb : BorelSpace (J → PathRecord) :=
    @Pi.borelSpace J (fun _ => PathRecord) _ _ _ (fun _ => inferInstance) (fun _ => inferInstance)
  refine lintegral_of_encoded_limit hμ (fun n => hB (u n)) hcover'
    (X := fun n => X (u n)) (fun n => hm (u n)) ν (fun n => hlaw (u n))
    q d hq hd y (fun _ _ => funext fun _ => decode_encode_child _ _ _ _)
    (fun _ => funext fun _ => decode_encode_child _ _ _ _) ?_ φ hφ
  filter_upwards [hr, hgood, herr, hcover'] with x hxr hx he hc
  refine tendsto_pi_nhds.mpr fun i => tendsto_encoded_child (e x) (s x) (U i x) (h x)
    hx.1 hxr (hx.2 i) u hu fun j => ?_
  filter_upwards [he (i, j), hc] with n hn hbn ha
  exact by_contra fun hnot => hn ⟨⟨hbn, ha⟩, hnot⟩

end LISPowerLaw.Proofs.StrongBranching

end
