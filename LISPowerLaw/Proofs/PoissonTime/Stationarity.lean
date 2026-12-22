module

public import LISPowerLaw.Proofs.PoissonTime.Slab
public import LISPowerLaw.Proofs.PoissonRM.Moments
public import LISPowerLaw.Proofs.PoissonRM.All
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory LISPowerLaw.Proofs.P2Mirror
open scoped ENNReal NNReal

theorem map_sub_restrict_lebesgueNNRealM (s : ℝ≥0) :
    Measure.map (fun u : ℝ≥0 => u - s)
      (lebesgueNNRealM.restrict (Set.Ici s)) = lebesgueNNRealM := by
  let shifted : Measure ℝ≥0 := Measure.map (fun u : ℝ≥0 => u - s)
    (lebesgueNNRealM.restrict (Set.Ici s))
  have hpre (a b : ℝ≥0) :
      (fun u : ℝ≥0 => u - s) ⁻¹' Set.Ico a b ∩ Set.Ici s = Set.Ico (s + a) (s + b) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨⟨hau, hub⟩, hsu⟩
      have hsub : ((u - s : ℝ≥0) : ℝ) = (u : ℝ) - (s : ℝ) := by
        exact_mod_cast (NNReal.coe_sub hsu)
      constructor
      · exact_mod_cast (show (s : ℝ) + (a : ℝ) ≤ (u : ℝ) by
          have : (a : ℝ) ≤ (u : ℝ) - (s : ℝ) := by exact_mod_cast hau
          linarith)
      · exact_mod_cast (show (u : ℝ) < (s : ℝ) + (b : ℝ) by
          have : (u : ℝ) - (s : ℝ) < (b : ℝ) := by exact_mod_cast hub
          linarith)
    · rintro ⟨hsau, hub⟩
      have hsu : s ≤ u := le_trans (le_add_of_nonneg_right (a.val_nonneg)) hsau
      have hsub : ((u - s : ℝ≥0) : ℝ) = (u : ℝ) - (s : ℝ) := by
        exact_mod_cast (NNReal.coe_sub hsu)
      refine ⟨⟨?_, ?_⟩, hsu⟩
      · exact_mod_cast (show (a : ℝ) ≤ (u : ℝ) - (s : ℝ) by linarith)
      · exact_mod_cast (show (u : ℝ) - (s : ℝ) < (b : ℝ) by linarith)
  have hIco (a b : ℝ≥0) (hab : a < b) :
      shifted (Set.Ico a b) = lebesgueNNRealM (Set.Ico a b) := by
    change Measure.map (fun u : ℝ≥0 => u - s)
      (lebesgueNNRealM.restrict (Set.Ici s)) (Set.Ico a b) = _
    rw [Measure.map_apply (measurable_sub_const s) measurableSet_Ico,
      Measure.restrict_apply (by measurability)]
    rw [hpre a b, lebesgueNNRealM_Ico (s + a) (s + b) (by gcongr),
      lebesgueNNRealM_Ico a b hab.le]
    congr 1
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by gcongr), NNReal.coe_sub hab.le,
      NNReal.coe_add, NNReal.coe_add]
    ring
  apply MeasureTheory.Measure.ext_of_Ico' shifted lebesgueNNRealM
  · intro a b hab
    rw [hIco a b hab, lebesgueNNRealM_Ico a b hab.le]
    exact ENNReal.coe_ne_top
  · intro a b hab
    exact hIco a b hab

theorem map_timeShift_restrict_product_intensity {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ] (s : ℝ≥0) :
    Measure.map (Prod.map (fun u : ℝ≥0 => u - s) (id : E → E))
      ((lebesgueNNRealM.prod μ).restrict (Set.Ici s ×ˢ Set.univ)) =
        lebesgueNNRealM.prod μ := by
  rw [← Measure.restrict_prod_eq_prod_univ]
  rw [← Measure.map_prod_map (lebesgueNNRealM.restrict (Set.Ici s)) μ
    (measurable_sub_const s) measurable_id]
  rw [map_sub_restrict_lebesgueNNRealM]
  simp

theorem IsLaplacePRM.timeShift_restrict {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ)) (s : ℝ≥0) :
    IsLaplacePRM (fun ω =>
      ((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
        (Prod.map (fun u : ℝ≥0 => u - s) (id : E → E))) P
      (lebesgueNNRealM.prod μ) := by
  let B : Set (ℝ≥0 × E) := Set.Ici s ×ˢ Set.univ
  let T : (ℝ≥0 × E) → (ℝ≥0 × E) := Prod.map (fun u => u - s) id
  have hB : MeasurableSet B := MeasurableSet.prod measurableSet_Ici MeasurableSet.univ
  have hT : Measurable T := (measurable_sub_const s).prodMap measurable_id
  have hshift : ((lebesgueNNRealM.prod μ).restrict B).map T =
      lebesgueNNRealM.prod μ := by
    simpa only [B, T] using map_timeShift_restrict_product_intensity (μ := μ) s
  have hsig : SigmaFinite (((lebesgueNNRealM.prod μ).restrict B).map T) := by
    rw [hshift]
    infer_instance
  have hrestricted :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.restrict hN hB
  have hmapped :=
    @LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.map _ _ _ _ _ _ _ _
      hrestricted _ _ T hT hsig
  simpa only [hshift] using hmapped

theorem lintegral_timeShift_restrict_slab {E : Type*} [MeasurableSpace E]
    (m : Measure (ℝ≥0 × E)) (s t : ℝ≥0) (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, f z.2 ∂
        ((m.restrict (Set.Ici s ×ˢ Set.univ)).map
          (Prod.map (fun u : ℝ≥0 => u - s) (id : E → E))) =
      ∫⁻ z in {z : ℝ≥0 × E | s ≤ z.1 ∧ z.1 ≤ s + t}, f z.2 ∂m := by
  let T : (ℝ≥0 × E) → (ℝ≥0 × E) := Prod.map (fun u => u - s) id
  let C : Set (ℝ≥0 × E) := {z | z.1 ≤ t}
  let B : Set (ℝ≥0 × E) := Set.Ici s ×ˢ Set.univ
  have hT : Measurable T := (measurable_sub_const s).prodMap measurable_id
  have hC : MeasurableSet C := measurableSet_le measurable_fst measurable_const
  have hpre : T ⁻¹' C ∩ B = {z : ℝ≥0 × E | s ≤ z.1 ∧ z.1 ≤ s + t} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, T, C, B, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_Ici, Set.mem_univ]
    simp only [and_true]
    constructor
    · rintro ⟨ht, hs⟩
      refine ⟨hs, ?_⟩
      have hsub : ((z.1 - s : ℝ≥0) : ℝ) = (z.1 : ℝ) - (s : ℝ) :=
        NNReal.coe_sub hs
      have htR : (z.1 : ℝ) - (s : ℝ) ≤ (t : ℝ) := by
        rw [← hsub]
        exact_mod_cast ht
      have hsum : ((s + t : ℝ≥0) : ℝ) = (s : ℝ) + (t : ℝ) := by
        rw [NNReal.coe_add]
      have : (z.1 : ℝ) ≤ ((s + t : ℝ≥0) : ℝ) := by rw [hsum]; linarith
      exact_mod_cast this
    · rintro ⟨hs, ht⟩
      refine ⟨?_, hs⟩
      have hsub : ((z.1 - s : ℝ≥0) : ℝ) = (z.1 : ℝ) - (s : ℝ) :=
        NNReal.coe_sub hs
      have hsum : ((s + t : ℝ≥0) : ℝ) = (s : ℝ) + (t : ℝ) := by
        rw [NNReal.coe_add]
      have htR : (z.1 : ℝ) - (s : ℝ) ≤ (t : ℝ) := by
        have ht' : (z.1 : ℝ) ≤ ((s + t : ℝ≥0) : ℝ) := by exact_mod_cast ht
        rw [hsum] at ht'
        linarith
      have htCast : ((z.1 - s : ℝ≥0) : ℝ) ≤ (t : ℝ) := by rw [hsub]; exact htR
      exact_mod_cast htCast
  change ∫⁻ z in C, (f ∘ Prod.snd) z ∂(m.restrict B).map T = _
  rw [MeasureTheory.setLIntegral_map hC (hf.comp measurable_snd) hT]
  change ∫⁻ z, (f ∘ Prod.snd) (T z) ∂((m.restrict B).restrict (T ⁻¹' C)) = _
  rw [Measure.restrict_restrict (hC.preimage hT), hpre]
  change ∫⁻ z in {z : ℝ≥0 × E | s ≤ z.1 ∧ z.1 ≤ s + t}, f z.2 ∂m = _
  rfl

theorem IsLaplacePRM.ae_lintegral_timeShift_restrict_slab_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂
          ((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
            (Prod.map (fun u : ℝ≥0 => u - s) (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))) =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s < z.1 ∧ z.1 ≤ s + t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
  have hzero := IsLaplacePRM.ae_lintegral_size_time_singleton_zero hN hNm s
  filter_upwards [hzero] with ω hω
  have hclosed : {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s ≤ z.1 ∧ z.1 ≤ s + t} =
      {z | z.1 = s} ∪ {z | s < z.1 ∧ z.1 ≤ s + t} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hs, ht⟩
      by_cases heq : z.1 = s
      · exact Or.inl heq
      · exact Or.inr ⟨lt_of_le_of_ne hs (Ne.symm heq), ht⟩
    · rintro (heq | ⟨hs, ht⟩)
      · exact ⟨le_of_eq heq.symm, by rw [heq]; exact le_add_of_nonneg_right t.2⟩
      · exact ⟨hs.le, ht⟩
  have hdis : Disjoint {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = s}
      {z | s < z.1 ∧ z.1 ≤ s + t} := by
    rw [Set.disjoint_left]
    intro z hleft hright
    change z.1 = s at hleft
    exact (not_lt_of_ge (le_of_eq hleft)) hright.1
  have hsplit :
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s ≤ z.1 ∧ z.1 ≤ s + t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = s},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω +
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s < z.1 ∧ z.1 ≤ s + t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    rw [hclosed]
    exact lintegral_union
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)) hdis
  have hclosed_open :
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s ≤ z.1 ∧ z.1 ≤ s + t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s < z.1 ∧ z.1 ≤ s + t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    rw [hsplit, hω]
    simp
  rw [lintegral_timeShift_restrict_slab (N ω) s t
    (fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (x : ℝ))
    (ENNReal.measurable_ofReal.comp measurable_subtypeVal)]
  exact hclosed_open

theorem IsLaplacePRM.ae_time_slab_increment_eq_shifted_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (s t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s + t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal -
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal =
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂
          ((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
            (Prod.map (fun u : ℝ≥0 => u - s)
              (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)))).toReal := by
  have hfinite := IsLaplacePRM.ae_all_time_slab_size_ne_top hN hν
  have hshift := IsLaplacePRM.ae_lintegral_timeShift_restrict_slab_Ioc hN hNm s t
  filter_upwards [hfinite, hshift] with ω hω hshiftω
  let A : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ s}
  let B : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | s < z.1 ∧ z.1 ≤ s + t}
  let C : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ s + t}
  let f : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (x : ℝ)
  have hUnion : C = A ∪ B := by
    ext z
    simp only [A, B, C, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hz
      by_cases hzs : z.1 ≤ s
      · exact Or.inl hzs
      · exact Or.inr ⟨lt_of_not_ge hzs, hz⟩
    · rintro (hz | ⟨hzs, hz⟩)
      · exact hz.trans (le_add_of_nonneg_right t.2)
      · exact hz
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact (not_lt_of_ge hzA) hzB.1
  have hBmeas : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hsum :
      ∫⁻ z in C, f z.2 ∂N ω =
        (∫⁻ z in A, f z.2 ∂N ω) + (∫⁻ z in B, f z.2 ∂N ω) := by
    rw [hUnion]
    exact lintegral_union hBmeas hdis
  have hbig : (∫⁻ z in C, f z.2 ∂N ω) ≠ ∞ := by
    simpa [C, f] using hω (s + t)
  have hsmall : (∫⁻ z in A, f z.2 ∂N ω) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (le_add_right le_rfl)
    rw [← hsum]
    exact lt_top_iff_ne_top.mpr hbig
  have hinterval : (∫⁻ z in B, f z.2 ∂N ω) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (le_add_left le_rfl)
    rw [← hsum]
    exact lt_top_iff_ne_top.mpr hbig
  have hreal :
      (∫⁻ z in C, f z.2 ∂N ω).toReal -
        (∫⁻ z in A, f z.2 ∂N ω).toReal =
      (∫⁻ z in B, f z.2 ∂N ω).toReal := by
    rw [hsum, ENNReal.toReal_add hsmall hinterval]
    ring
  rw [hshiftω]
  simpa [A, B, C, f] using hreal

theorem integrable_nat_mul_laplace_defect {ν : Measure (Set.Ioi (0 : ℝ))}
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (k : ℕ) :
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-((k : ℝ) * (x : ℝ)))) ν := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-((k : ℝ) * (x : ℝ)))
  let d₁ : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(x : ℝ))
  have hdMeas : Measurable d := by
    dsimp [d]
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_const.mul measurable_subtypeVal)))
  have hpow (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
      1 - y ^ n ≤ (n : ℝ) * (1 - y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hrec : 1 - y ^ n * y = (1 - y ^ n) + y ^ n * (1 - y) := by ring
      rw [hrec]
      have hpowLe : y ^ n ≤ 1 := by
        exact pow_le_one₀ hy0 hy1
      have hdefNonneg : 0 ≤ 1 - y := sub_nonneg.mpr hy1
      rw [Nat.cast_succ]
      calc
        (1 - y ^ n) + y ^ n * (1 - y)
            ≤ (n : ℝ) * (1 - y) + 1 * (1 - y) := by
                gcongr
        _ = ((n : ℝ) + 1) * (1 - y) := by ring
  have hbound (x : Set.Ioi (0 : ℝ)) : ‖d x‖ ≤ (k : ℝ) * d₁ x := by
    have hexp0 : 0 ≤ Real.exp (-(x : ℝ)) := Real.exp_nonneg _
    have hexp1 : Real.exp (-(x : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.property.le)
    have hd0 : 0 ≤ d x := by
      dsimp [d]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by have hk : 0 ≤ (k : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg _) x.property.le
            exact neg_nonpos.mpr hk))
    have hineq : d x ≤ (k : ℝ) * d₁ x := by
      dsimp [d, d₁]
      have hexpPow : Real.exp (-((k : ℝ) * (x : ℝ))) =
          Real.exp (-(x : ℝ)) ^ k := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      rw [hexpPow]
      exact hpow (Real.exp (-(x : ℝ))) hexp0 hexp1 k
    rw [Real.norm_eq_abs, abs_of_nonneg hd0]
    exact hineq
  have hdDom : Integrable (fun x => (k : ℝ) * d₁ x) ν := by
    simpa only [d₁, mul_comm] using hν.const_mul (k : ℝ)
  have hdInt := hdDom.mono' hdMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d x from by
        dsimp [d]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          have hk : 0 ≤ (k : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg _) x.property.le
          exact neg_nonpos.mpr hk)))]
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d x from by
        dsimp [d]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
          have hk : 0 ≤ (k : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg _) x.property.le
          exact neg_nonpos.mpr hk)))] using hbound x)
  simpa only [d] using hdInt

theorem integrable_time_slab_laplace_defect_nat_mul {ν : Measure (Set.Ioi (0 : ℝ))}
    [SigmaFinite ν]
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (u : ℝ≥0) (k : ℕ) :
    Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      if z.1 ≤ u then 1 - Real.exp (-((k : ℝ) * (z.2 : ℝ))) else 0)
      (lebesgueNNRealM.prod ν) := by
  let timeWeight : ℝ≥0 → ℝ := (Set.Iic u).indicator (fun _ => (1 : ℝ))
  let markWeight : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    1 - Real.exp (-((k : ℝ) * (x : ℝ)))
  have htime : Integrable timeWeight lebesgueNNRealM := by
    change Integrable ((Set.Iic u).indicator (fun _ => (1 : ℝ))) lebesgueNNRealM
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const
      (by rw [lebesgueNNRealM_Iic]; simp)
      (by finiteness)
  have hmark : Integrable markWeight ν := integrable_nat_mul_laplace_defect hν k
  have hprod : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) (lebesgueNNRealM.prod ν) := htime.mul_prod hmark
  have hEq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) = fun z =>
        if z.1 ≤ u then 1 - Real.exp (-((k : ℝ) * (z.2 : ℝ))) else 0 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [timeWeight, markWeight, hz]
  exact hprod.congr (Filter.Eventually.of_forall fun z => congrFun hEq z)

theorem integrable_real_mul_laplace_defect {ν : Measure (Set.Ioi (0 : ℝ))}
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-(q * (x : ℝ)))) ν := by
  let k : ℕ := ⌈q⌉₊
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(q * (x : ℝ)))
  let dk : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-((k : ℝ) * (x : ℝ)))
  have hqk : q ≤ (k : ℝ) := by
    dsimp [k]
    exact Nat.le_ceil q
  have hdk : Integrable dk ν := by
    simpa only [dk] using integrable_nat_mul_laplace_defect hν k
  have hdMeas : Measurable d := by
    dsimp [d]
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_const.mul measurable_subtypeVal)))
  have hdNonneg (x : Set.Ioi (0 : ℝ)) : 0 ≤ d x := by
    dsimp [d]
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hq x.property.le)
  have hdkNonneg (x : Set.Ioi (0 : ℝ)) : 0 ≤ dk x := by
    dsimp [dk]
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) x.property.le)
  have hbound (x : Set.Ioi (0 : ℝ)) : ‖d x‖ ≤ ‖dk x‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hdNonneg x),
      Real.norm_eq_abs, abs_of_nonneg (hdkNonneg x)]
    dsimp [d, dk]
    have hmul : q * (x : ℝ) ≤ (k : ℝ) * (x : ℝ) :=
      mul_le_mul_of_nonneg_right hqk x.property.le
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hmul)) 1
  exact hdk.mono' hdMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hdkNonneg x)] using hbound x)

theorem integrable_time_slab_laplace_defect_real_mul {ν : Measure (Set.Ioi (0 : ℝ))}
    [SigmaFinite ν]
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (u : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      if z.1 ≤ u then 1 - Real.exp (-(q * (z.2 : ℝ))) else 0)
      (lebesgueNNRealM.prod ν) := by
  let timeWeight : ℝ≥0 → ℝ := (Set.Iic u).indicator (fun _ => (1 : ℝ))
  let markWeight : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(q * (x : ℝ)))
  have htime : Integrable timeWeight lebesgueNNRealM := by
    change Integrable ((Set.Iic u).indicator (fun _ => (1 : ℝ))) lebesgueNNRealM
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const
      (by rw [lebesgueNNRealM_Iic]; simp)
      (by finiteness)
  have hmark : Integrable markWeight ν := integrable_real_mul_laplace_defect hν hq
  have hprod : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) (lebesgueNNRealM.prod ν) := htime.mul_prod hmark
  have hEq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) = fun z =>
        if z.1 ≤ u then 1 - Real.exp (-(q * (z.2 : ℝ))) else 0 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [timeWeight, markWeight, hz]
  exact hprod.congr (Filter.Eventually.of_forall fun z => congrFun hEq z)

theorem integral_time_slab_laplace_defect_real_mul {ν : Measure (Set.Ioi (0 : ℝ))}
    [SigmaFinite ν]
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (u : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    ∫ z : ℝ≥0 × Set.Ioi (0 : ℝ),
      (if z.1 ≤ u then 1 - Real.exp (-(q * (z.2 : ℝ))) else 0)
        ∂(lebesgueNNRealM.prod ν) =
      (u : ℝ) * ∫ x, 1 - Real.exp (-(q * (x : ℝ))) ∂ν := by
  let timeWeight : ℝ≥0 → ℝ := (Set.Iic u).indicator (fun _ => (1 : ℝ))
  let markWeight : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(q * (x : ℝ)))
  have htime : Integrable timeWeight lebesgueNNRealM := by
    change Integrable ((Set.Iic u).indicator (fun _ => (1 : ℝ))) lebesgueNNRealM
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const
      (by rw [lebesgueNNRealM_Iic]; simp)
      (by finiteness)
  have hmark : Integrable markWeight ν := integrable_real_mul_laplace_defect hν hq
  have hprod : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) (lebesgueNNRealM.prod ν) := htime.mul_prod hmark
  have hEq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) = fun z =>
        if z.1 ≤ u then 1 - Real.exp (-(q * (z.2 : ℝ))) else 0 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [timeWeight, markWeight, hz]
  calc
    _ = ∫ z, timeWeight z.1 * markWeight z.2 ∂(lebesgueNNRealM.prod ν) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => (congrFun hEq z).symm
    _ = (∫ u, timeWeight u ∂lebesgueNNRealM) * ∫ x, markWeight x ∂ν :=
      integral_prod_mul timeWeight markWeight
    _ = (u : ℝ) * ∫ x, 1 - Real.exp (-(q * (x : ℝ))) ∂ν := by
      have htimeVal : ∫ u, timeWeight u ∂lebesgueNNRealM = (u : ℝ) := by
        simp [timeWeight, Measure.real_def, lebesgueNNRealM_Iic]
      rw [htimeVal]

set_option linter.style.haveILetI false in
theorem IsLaplacePRM.laplace_time_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (t : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => Real.exp (-q *
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal)) P ∧
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))) ν ∧
    ∫ ω, Real.exp (-q *
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) ∂P =
      Real.exp (-(t : ℝ) * ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂ν) := by
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ t}
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ := S.indicator (fun z => q * (z.2 : ℝ))
  let X : Ω → ℝ := fun ω =>
    (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hmark : Measurable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => (z.2 : ℝ)) :=
    measurable_snd.subtypeVal
  have hf : Measurable f := (measurable_const.mul hmark).indicator hS
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z ∈ S
    · simp [f, hz]
      exact mul_nonneg hq z.2.property.le
    · simp [f, hz]
  have hfi : Integrable (fun z => 1 - Real.exp (-f z))
      (lebesgueNNRealM.prod ν) := by
    have hprod := integrable_time_slab_laplace_defect_real_mul hν t hq
    have heq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => 1 - Real.exp (-f z)) = fun z =>
        if z.1 ≤ t then 1 - Real.exp (-q * (z.2 : ℝ)) else 0 := by
      funext z
      by_cases hz : z.1 ≤ t <;> simp [f, S, hz]
    simpa only [heq, neg_mul] using hprod
  have hLap := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.laplace_of_integrable
    hN f hf hf0 hfi
  have hfinite := IsLaplacePRM.ae_lintegral_size_time_slab_ne_top hN hν t
  have hXfull : AEMeasurable (fun ω =>
      (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ)) z ∂N ω).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_lintegral
        ((ENNReal.measurable_ofReal.comp hmark).indicator hS)).comp_aemeasurable hNm)
  have hXeq : (fun ω =>
      (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ)) z ∂N ω).toReal) =ᵐ[P] X := by
    filter_upwards with ω
    dsimp [X]
    rw [MeasureTheory.lintegral_indicator hS]
  have hXmeas : AEMeasurable X P := hXfull.congr hXeq
  have hExpAEStrong : AEStronglyMeasurable
      (fun ω => Real.exp (-q * X ω)) P :=
    (((Real.continuous_exp.measurable.comp
      (measurable_const.neg.mul measurable_id)).comp_aemeasurable hXmeas).aestronglyMeasurable)
  have hXnonneg (ω : Ω) : 0 ≤ X ω := by
    dsimp [X]
    exact ENNReal.toReal_nonneg
  have hExpBound : ∀ᵐ ω ∂P, ‖Real.exp (-q * X ω)‖ ≤ 1 := by
    filter_upwards with ω
    have harg : -q * X ω = -(q * X ω) := by ring
    rw [harg]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hq (hXnonneg ω))
  haveI : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [hN.1.measure_univ]
    norm_num
  have hExpIntegrable : Integrable (fun ω => Real.exp (-q * X ω)) P :=
    (integrable_const (1 : ℝ)).mono' hExpAEStrong (by
      filter_upwards [hExpBound] with ω hω
      simpa using hω)
  have hscale (ω : Ω) :
      ∫⁻ z, ENNReal.ofReal (f z) ∂N ω =
        ENNReal.ofReal q * ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    calc
      _ = ∫⁻ z in S, ENNReal.ofReal (q * (z.2 : ℝ)) ∂N ω := by
        rw [← MeasureTheory.lintegral_indicator hS]
        apply lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ S <;> simp [f, S, hz]
      _ = ∫⁻ z in S, ENNReal.ofReal q * ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
        apply lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        rw [show q * (z.2 : ℝ) = (z.2 : ℝ) * q by ring,
          ENNReal.ofReal_mul z.2.property.le, mul_comm]
      _ = ENNReal.ofReal q * ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
        exact lintegral_const_mul (ENNReal.ofReal q)
          (ENNReal.measurable_ofReal.comp hmark)
  have hExpEq : ∀ᵐ ω ∂P,
      Real.exp (-q * X ω) = Real.exp
        (-((∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal)) := by
    filter_upwards [hfinite] with ω hω
    rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]
    congr 1
    dsimp [X]
    ring
  have hExpectation : ∫ ω, Real.exp (-q * X ω) ∂P =
      Real.exp (-∫ z, 1 - Real.exp (-f z) ∂(lebesgueNNRealM.prod ν)) := by
    calc
      _ = ∫ ω, Real.exp (-((∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal)) ∂P :=
        integral_congr_ae hExpEq
      _ = _ := hLap.2
  have hDefect := integral_time_slab_laplace_defect_real_mul hν t hq
  refine ⟨hExpIntegrable, ?_, ?_⟩
  · simpa [neg_mul] using integrable_real_mul_laplace_defect hν hq
  rw [hExpectation]
  have hEq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => 1 - Real.exp (-f z)) = fun z =>
      if z.1 ≤ t then 1 - Real.exp (-(q * (z.2 : ℝ))) else 0 := by
    funext z
    by_cases hz : z.1 ≤ t <;> simp [f, S, hz]
  rw [show (∫ z, 1 - Real.exp (-f z) ∂(lebesgueNNRealM.prod ν)) =
      ∫ z, (if z.1 ≤ t then 1 - Real.exp (-(q * (z.2 : ℝ))) else 0)
        ∂(lebesgueNNRealM.prod ν) from by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z => congrFun hEq z]
  rw [hDefect]
  congr 1
  ring_nf

theorem IsLaplacePRM.hasLaw_lintegral_toReal_of_laplace_multiples
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {N N' : Ω → Measure α}
    (hN : IsLaplacePRM N P μ) (hN' : IsLaplacePRM N' P μ)
    (hNm : AEMeasurable N P) (hN'm : AEMeasurable N' P)
    (f : α → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : ∀ k : ℕ, Integrable (fun x => 1 - Real.exp (-((k : ℝ) * f x))) μ) :
    HasLaw (fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal)
      (P.map (fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂N' ω).toReal)) P := by
  let X : Ω → ℝ := fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal
  let X' : Ω → ℝ := fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂N' ω).toReal
  let Y : Ω → ℝ := fun ω => Real.exp (-X ω)
  let Y' : Ω → ℝ := fun ω => Real.exp (-X' ω)
  have hXmeas : AEMeasurable X P := by
    dsimp [X]
    exact ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp_aemeasurable hNm)
  have hX'meas : AEMeasurable X' P := by
    dsimp [X']
    exact ENNReal.measurable_toReal.comp_aemeasurable
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp_aemeasurable hN'm)
  have hYmeas : AEMeasurable Y P := by
    dsimp [Y]
    exact (Real.continuous_exp.measurable.comp measurable_neg).comp_aemeasurable hXmeas
  have hY'meas : AEMeasurable Y' P := by
    dsimp [Y']
    exact (Real.continuous_exp.measurable.comp measurable_neg).comp_aemeasurable hX'meas
  have hXnonneg (ω : Ω) : 0 ≤ X ω := by
    dsimp [X]
    exact ENNReal.toReal_nonneg
  have hX'nonneg (ω : Ω) : 0 ≤ X' ω := by
    dsimp [X']
    exact ENNReal.toReal_nonneg
  have hYbounds (ω : Ω) : Y ω ∈ Set.Icc 0 1 := by
    constructor
    · dsimp [Y]
      positivity
    · dsimp [Y]
      exact Real.exp_le_one_iff.mpr (by linarith [hXnonneg ω])
  have hY'bounds (ω : Ω) : Y' ω ∈ Set.Icc 0 1 := by
    constructor
    · dsimp [Y']
      positivity
    · dsimp [Y']
      exact Real.exp_le_one_iff.mpr (by linarith [hX'nonneg ω])
  have hYlaw : HasLaw Y (P.map Y) P := hasLaw_map hYmeas
  have hY'law : HasLaw Y' (P.map Y') P := hasLaw_map hY'meas
  have hFiniteY : IsFiniteMeasure (P.map Y) := by
    refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hYmeas MeasurableSet.univ]
    simpa using (hN.1.measure_univ ▸ (by norm_num : (1 : ℝ≥0∞) < ∞))
  have hFiniteY' : IsFiniteMeasure (P.map Y') := by
    refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hY'meas MeasurableSet.univ]
    simpa using (hN.1.measure_univ ▸ (by norm_num : (1 : ℝ≥0∞) < ∞))
  have hMom : ∀ k : ℕ, ∫ y, y ^ k ∂P.map Y = ∫ y, y ^ k ∂P.map Y' := by
    intro k
    have hpow : Measurable (fun y : ℝ => y ^ k) := by fun_prop
    have hLapN := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.laplace_of_integrable hN (fun x => (k : ℝ) * f x)
      (by fun_prop) (fun x => mul_nonneg (Nat.cast_nonneg _) (hf0 x)) (hfi k)
    have hLapN' := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.laplace_of_integrable hN' (fun x => (k : ℝ) * f x)
      (by fun_prop) (fun x => mul_nonneg (Nat.cast_nonneg _) (hf0 x)) (hfi k)
    have hfiniteN := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.laplace_of_integrable hN f hf hf0
      (by simpa using hfi 1)
    have hfiniteN' := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.laplace_of_integrable hN' f hf hf0
      (by simpa using hfi 1)
    have hscaleN (ω : Ω) :
        (∫⁻ x, ENNReal.ofReal ((k : ℝ) * f x) ∂N ω) =
          ENNReal.ofReal (k : ℝ) * ∫⁻ x, ENNReal.ofReal (f x) ∂N ω := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (f x) ∂N ω := by
          congr 1
          funext x
          rw [show (k : ℝ) * f x = f x * (k : ℝ) by ring,
            ENNReal.ofReal_mul (hf0 x), mul_comm]
        _ = _ := lintegral_const_mul (ENNReal.ofReal (k : ℝ))
          (ENNReal.measurable_ofReal.comp hf)
    have hscaleN' (ω : Ω) :
        (∫⁻ x, ENNReal.ofReal ((k : ℝ) * f x) ∂N' ω) =
          ENNReal.ofReal (k : ℝ) * ∫⁻ x, ENNReal.ofReal (f x) ∂N' ω := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (f x) ∂N' ω := by
          congr 1
          funext x
          rw [show (k : ℝ) * f x = f x * (k : ℝ) by ring,
            ENNReal.ofReal_mul (hf0 x), mul_comm]
        _ = _ := lintegral_const_mul (ENNReal.ofReal (k : ℝ))
          (ENNReal.measurable_ofReal.comp hf)
    have hYpowN : ∀ᵐ ω ∂P,
        Y ω ^ k = Real.exp
          (-((∫⁻ x, ENNReal.ofReal ((k : ℝ) * f x) ∂N ω).toReal)) := by
      filter_upwards [hfiniteN.1] with ω hω
      rw [hscaleN]
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Nat.cast_nonneg k)]
      dsimp [Y, X]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    have hYpowN' : ∀ᵐ ω ∂P,
        Y' ω ^ k = Real.exp
          (-((∫⁻ x, ENNReal.ofReal ((k : ℝ) * f x) ∂N' ω).toReal)) := by
      filter_upwards [hfiniteN'.1] with ω hω
      rw [hscaleN']
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Nat.cast_nonneg k)]
      dsimp [Y', X']
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    calc
      _ = ∫ ω, Y ω ^ k ∂P :=
        integral_map hYmeas hpow.aestronglyMeasurable
      _ = ∫ ω, Real.exp
          (-((∫⁻ x, ENNReal.ofReal ((k : ℝ) * f x) ∂N ω).toReal)) ∂P :=
        integral_congr_ae hYpowN
      _ = Real.exp (-∫ x, 1 - Real.exp (-((k : ℝ) * f x)) ∂μ) := hLapN.2
      _ = ∫ ω, Real.exp
          (-((∫⁻ x, ENNReal.ofReal ((k : ℝ) * f x) ∂N' ω).toReal)) ∂P := hLapN'.2.symm
      _ = ∫ ω, Y' ω ^ k ∂P := (integral_congr_ae hYpowN').symm
      _ = _ := (integral_map hY'meas hpow.aestronglyMeasurable).symm
  have hsupport : (P.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hYmeas
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with ω
    exact fun hmem => hmem (hYbounds ω)
  have hsupport' : (P.map Y') (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY'meas
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with ω
    exact fun hmem => hmem (hY'bounds ω)
  have hYlawEq : P.map Y = P.map Y' :=
    @LISPowerLaw.Proofs.PoissonRM.measure_eq_of_moments_eq (P.map Y) (P.map Y')
      hFiniteY hFiniteY' hsupport hsupport' hMom
  have hEmbedding : MeasurableEmbedding (fun x : ℝ => Real.exp (-x)) :=
    Real.isOpenEmbedding_exp.measurableEmbedding.comp measurableEmbedding_neg
  have hmapEq : (P.map X).map (fun x : ℝ => Real.exp (-x)) =
      (P.map X').map (fun x : ℝ => Real.exp (-x)) := by
    have hEmbX : AEMeasurable (fun x : ℝ => Real.exp (-x)) (P.map X) :=
      hEmbedding.measurable.aemeasurable
    have hEmbX' : AEMeasurable (fun x : ℝ => Real.exp (-x)) (P.map X') :=
      hEmbedding.measurable.aemeasurable
    calc
      _ = P.map Y := hEmbX.map_map_of_aemeasurable hXmeas
      _ = P.map Y' := hYlawEq
      _ = _ := (hEmbX'.map_map_of_aemeasurable hX'meas).symm
  have hXlawEq : P.map X = P.map X' := hEmbedding.map_injective hmapEq
  refine ⟨hXmeas, ?_⟩
  simpa only [X, X'] using hXlawEq

theorem IsLaplacePRM.hasLaw_time_slab_increment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (s t : ℝ≥0) :
    HasLaw
      (fun ω =>
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s + t},
          ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal -
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s},
          ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal)
      (P.map (fun ω =>
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
          ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal)) P := by
  let B : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := Set.Ici s ×ˢ Set.univ
  let T : (ℝ≥0 × Set.Ioi (0 : ℝ)) → (ℝ≥0 × Set.Ioi (0 : ℝ)) :=
    Prod.map (fun u => u - s) id
  let Nshift : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) := fun ω =>
    ((N ω).restrict B).map T
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ t}
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ := S.indicator (fun z => (z.2 : ℝ))
  have hB : MeasurableSet B := MeasurableSet.prod measurableSet_Ici MeasurableSet.univ
  have hT : Measurable T := (measurable_sub_const s).prodMap measurable_id
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hf : Measurable f := measurable_snd.subtypeVal.indicator hS
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z ∈ S
    · simp [f, hz]
      exact z.2.property.le
    · simp [f, hz]
  have hfi : ∀ k : ℕ, Integrable (fun z => 1 - Real.exp (-((k : ℝ) * f z)))
      (lebesgueNNRealM.prod ν) := by
    intro k
    have hk := integrable_time_slab_laplace_defect_nat_mul hν t k
    have heq : (fun z => 1 - Real.exp (-((k : ℝ) * f z))) = fun z =>
        if z.1 ≤ t then 1 - Real.exp (-((k : ℝ) * (z.2 : ℝ))) else 0 := by
      funext z
      by_cases hz : z.1 ≤ t <;> simp [f, S, hz]
    rw [heq]
    exact hk
  have hshiftPRM : IsLaplacePRM Nshift P (lebesgueNNRealM.prod ν) := by
    simpa [Nshift, B, T] using IsLaplacePRM.timeShift_restrict hN s
  have hNrestrictedMeas : AEMeasurable (fun ω => (N ω).restrict B) P :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.aemeasurable_restrict hNm hB
  have hNshiftMeas : AEMeasurable Nshift P := by
    dsimp [Nshift]
    exact (Measure.measurable_map T hT).comp_aemeasurable hNrestrictedMeas
  have hLaw := IsLaplacePRM.hasLaw_lintegral_toReal_of_laplace_multiples
    hshiftPRM hN hNshiftMeas hNm f hf hf0 hfi
  have hfullEq (m : Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) :
      ∫⁻ z, ENNReal.ofReal (f z) ∂m =
        ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂m := by
    calc
      _ = ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ)) z ∂m := by
        apply lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ S <;> simp [f, S, hz]
      _ = _ := MeasureTheory.lintegral_indicator hS _
  have hLawShift : HasLaw
      (fun ω => (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂Nshift ω).toReal)
      (P.map (fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal)) P := by
    refine hLaw.congr ?_
    filter_upwards with ω
    dsimp [Nshift]
    rw [hfullEq]
  have htargetMap : P.map (fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal) =
      P.map (fun ω => (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) := by
    congr 1
    funext ω
    rw [hfullEq]
  have hLaw' : HasLaw
      (fun ω => (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂Nshift ω).toReal)
      (P.map (fun ω => (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal)) P := by
    refine ⟨hLawShift.aemeasurable, ?_⟩
    rw [hLawShift.map_eq]
    exact htargetMap
  have hinc := IsLaplacePRM.ae_time_slab_increment_eq_shifted_slab hN hNm hν s t
  refine hLaw'.congr ?_
  filter_upwards [hinc] with ω hω
  simpa [Nshift, S, f] using hω

theorem IsLaplacePRM.ae_time_slab_increment_eq_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal -
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal =
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | s < z.1 ∧ z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal := by
  have hsum : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hinc := IsLaplacePRM.ae_time_slab_increment_eq_shifted_slab hN hNm hν s (t - s)
  have hinterval := IsLaplacePRM.ae_lintegral_timeShift_restrict_slab_Ioc
    hN hNm s (t - s)
  filter_upwards [hinc, hinterval] with ω hincω hintervalω
  rw [hsum] at hincω
  calc
    _ = (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t - s},
        ENNReal.ofReal (z.2 : ℝ) ∂((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
          (Prod.map (fun u : ℝ≥0 => u - s)
            (id : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)))).toReal := hincω
    _ = _ := by
      congr 1
      simpa only [hsum] using hintervalω

theorem IsLaplacePRM.iIndepFun_time_slab_increments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (n : ℕ) (s t : Fin n → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (hdisj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) :
    iIndepFun (fun i ω =>
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t i},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal -
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s i},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) P := by
  let B : Fin n → Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := fun i =>
    {z | s i < z.1 ∧ z.1 ≤ t i}
  let φ : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (z.2 : ℝ)
  let G : Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) → ℝ := fun m =>
    (∫⁻ z, φ z ∂m).toReal
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hdisjB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hdisj i j hij with h | h
    · exact (not_lt_of_ge (hzi.2.trans h)) hzj.1
    · exact (not_lt_of_ge (hzj.2.trans h)) hzi.1
  have hrestricted :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.iIndepFun_restrict hN hNm B hB hdisjB
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal
  have hG : Measurable G := by
    dsimp [G]
    exact ENNReal.measurable_toReal.comp (Measure.measurable_lintegral hφ)
  have hcomposed := hrestricted.comp (fun _ => G) (fun _ => hG)
  have hae : ∀ i, (fun ω =>
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t i},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal -
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s i},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) =ᵐ[P]
        fun ω => G ((N ω).restrict (B i)) := by
    intro i
    have hi := IsLaplacePRM.ae_time_slab_increment_eq_Ioc hN hNm hν (hst i)
    filter_upwards [hi] with ω hω
    simpa [G, φ, B] using hω
  exact (iIndepFun_congr hae).mpr hcomposed

end LISPowerLaw.Proofs.PoissonTime

end
