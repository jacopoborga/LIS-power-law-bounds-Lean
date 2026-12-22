module

public import LISPowerLaw.Proofs.Regularity.Core
public import LISPowerLaw.Proofs.Regularity.BrownianBridge
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.Regularity.BrownianAtoms
public import LISPowerLaw.Proofs.Regularity.BrownianMinima

/-! Local nullity of the level set at a strict interior local-minimum height. -/

@[expose] public section

open MeasureTheory Topology
open ProbabilityTheory
open scoped unitInterval NNReal ENNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

open LISPowerLaw.Proofs.Regularity
/-- A continuous path whose values agree only on a product-null set has null level sets. -/
theorem volume_levelSet_eq_zero_of_pair_eq_zero (f : C(I, ℝ))
    (hpair : volume {p : I × I | f p.1 = f p.2} = 0) (c : ℝ) :
    volume {t : I | f t = c} = 0 := by
  let E : Set I := {t | f t = c}
  have hmeasE : MeasurableSet E := by
    exact measurableSet_eq_fun f.continuous.measurable measurable_const
  by_contra hEzero
  have hEpos : 0 < volume E := pos_iff_ne_zero.mpr hEzero
  have hprodne : volume E * volume E ≠ 0 :=
    mul_ne_zero (ne_of_gt hEpos) (ne_of_gt hEpos)
  have hsubset : E ×ˢ E ⊆ {p : I × I | f p.1 = f p.2} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact hs.trans ht.symm
  have hprodzero : volume E * volume E = 0 := by
    rw [← Measure.prod_prod E E]
    have hpair' : (volume : Measure I).prod volume
        {p : I × I | f p.1 = f p.2} = 0 := by
      rw [← Measure.volume_eq_prod I I]
      exact hpair
    exact measure_mono_null hsubset hpair'
  exact hprodne hprodzero

/-- The volume of the equal-value pairs of a continuous path is a measurable path-space
functional. -/
theorem measurable_volume_pairEqual :
    Measurable (fun f : C(I, ℝ) => volume {p : I × I | f p.1 = f p.2}) := by
  let A : Set (C(I, ℝ) × (I × I)) := {z | z.1 z.2.1 = z.1 z.2.2}
  have hev₁ : Continuous fun z : C(I, ℝ) × (I × I) => z.1 z.2.1 :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hev₂ : Continuous fun z : C(I, ℝ) × (I × I) => z.1 z.2.2 :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hA : MeasurableSet A := by
    exact (isClosed_eq hev₁ hev₂).measurableSet
  have hsec : (fun f : C(I, ℝ) => volume {p : I × I | f p.1 = f p.2}) =
      fun f => volume ((fun p : I × I => (f, p)) ⁻¹' A) := by
    funext f
    rfl
  rw [hsec]
  exact measurable_measure_prodMk_left hA
/-- Almost every pair of times in the unit interval consists of distinct interior points. -/
theorem ae_pair_interior_ne :
    ∀ᵐ p : I × I ∂(volume : Measure (I × I)),
      0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧
        0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 ∧ p.1 ≠ p.2 := by
  have htime : ∀ᵐ t : I ∂(volume : Measure I),
      0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    rw [ae_iff]
    have hsubset : {t : I | ¬ (0 < (t : ℝ) ∧ (t : ℝ) < 1)} ⊆ {0, 1} := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases not_and_or.mp ht with ht | ht
      · left
        apply Subtype.ext
        exact le_antisymm (le_of_not_gt ht) t.2.1
      · right
        apply Subtype.ext
        exact le_antisymm t.2.2 (le_of_not_gt ht)
    have hzero : volume ({(0 : I), 1} : Set I) = 0 := by
      rw [show ({(0 : I), 1} : Set I) = {0} ∪ {1} by ext t; simp [or_comm]]
      apply le_antisymm
      · calc
          volume ({(0 : I)} ∪ {1}) ≤ volume {(0 : I)} + volume {(1 : I)} :=
            measure_union_le _ _
          _ = 0 := by simp [measure_singleton]
      · exact bot_le
    exact measure_mono_null hsubset hzero
  have hfstSet : MeasurableSet {p : I × I | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1} := by
    measurability
  have hfst : ∀ᵐ p : I × I ∂(volume : Measure (I × I)),
      0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 := by
    change ∀ᵐ p ∂(volume : Measure I).prod (volume : Measure I), _
    apply (Measure.ae_prod_iff_ae_ae hfstSet).2
    filter_upwards [htime] with s hs
    filter_upwards [] with t
    exact hs
  have hsndSet : MeasurableSet {p : I × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    measurability
  have hsnd : ∀ᵐ p : I × I ∂(volume : Measure (I × I)),
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := by
    change ∀ᵐ p ∂(volume : Measure I).prod (volume : Measure I), _
    apply (Measure.ae_prod_iff_ae_ae hsndSet).2
    filter_upwards [] with s
    filter_upwards [htime] with t ht
    exact ht
  have hdiag : ∀ᵐ p : I × I ∂(volume : Measure (I × I)), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hdiagzero : (volume : Measure (I × I)) {p : I × I | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod I I, Measure.measure_prod_null (by measurability)]
      filter_upwards [] with s
      simp
    simpa only [not_ne_iff] using hdiagzero
  filter_upwards [hfst, hsnd, hdiag] with p hp₁ hp₂ hpne
  exact ⟨hp₁.1, hp₁.2, hp₂.1, hp₂.2, hpne⟩

/-- At two distinct fixed interior times, a Brownian bridge almost surely has different values.
Condition on the Brownian path before the gap and on the increments after it; the gap increment
enters the bridge difference with a strictly positive coefficient. -/
theorem ae_brownianBridge_eval_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {s t : I} (hs₀ : 0 < (s : ℝ)) (ht₁ : (t : ℝ) < 1) (hst : s < t) :
    ∀ᵐ ω ∂P,
      LISPowerLaw.bridgePath W hcont ω s ≠ LISPowerLaw.bridgePath W hcont ω t := by
  let sN : ℝ≥0 := ⟨(s : ℝ), s.2.1⟩
  let tN : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
  have hstN : sN < tN := by exact_mod_cast hst
  have hgap : 0 < (tN : ℝ) - (sN : ℝ) ∧ (tN : ℝ) - (sN : ℝ) < 1 := by
    constructor
    · exact sub_pos.mpr (by exact_mod_cast hst)
    · have hsR : 0 < (sN : ℝ) := by exact_mod_cast hs₀
      have htR : (tN : ℝ) < 1 := by exact_mod_cast ht₁
      linarith
  let X : Ω → ℝ := fun ω => W tN ω - W sN ω
  let Z : Ω → ℝ := fun ω => W sN ω + (W 1 ω - W tN ω)
  let φ : (Set.Iic sN ⊕ Set.Ici tN → ℝ) → ℝ := fun r =>
    r (Sum.inl ⟨sN, le_rfl⟩) + r (Sum.inr ⟨1, by exact_mod_cast (le_of_lt ht₁)⟩)
  have hind : IndepFun X Z P := by
    simpa [X, Z, φ] using
      brownian_gap_increment_indep_residual_statistic hW hstN φ (by fun_prop)
  have hX : AEMeasurable X P := (hW.aemeasurable tN).sub (hW.aemeasurable sN)
  have hZ : AEMeasurable Z P := (hW.aemeasurable sN).add
    ((hW.aemeasurable 1).sub (hW.aemeasurable tN))
  have hvar : nnDist (tN : ℝ) (sN : ℝ) ≠ 0 := by
    intro hzero
    have hzeroR : (nnDist (tN : ℝ) (sN : ℝ) : ℝ) = 0 := by exact_mod_cast hzero
    have hdist : dist (tN : ℝ) (sN : ℝ) = 0 := by
      simpa only [dist_nnDist] using hzeroR
    have hts : (tN : ℝ) = sN := dist_eq_zero.mp hdist
    have hstR : (sN : ℝ) < tN := by exact_mod_cast hst
    exact (ne_of_gt hstR) hts
  have hXatom : NullSingletonClass (Measure.map X P) := by
    have hlaw := hW.hasLaw_sub tN sN
    change NullSingletonClass (Measure.map (W tN - W sN) P)
    rw [hlaw.map_eq]
    exact nullSingletonClass_gaussianReal hvar
  let F : ℝ × ℝ → ℝ := fun p =>
    (1 - ((tN : ℝ) - (sN : ℝ))) * p.1 - ((tN : ℝ) - (sN : ℝ)) * p.2
  have hF : Measurable F := by fun_prop
  have hstrict : ∀ z, StrictMono (fun x => F (x, z)) := by
    intro z x y hxy
    dsimp [F]
    have hcoef : 0 < 1 - ((tN : ℝ) - (sN : ℝ)) := by linarith [hgap.2]
    have hmul := mul_lt_mul_of_pos_left hxy hcoef
    nlinarith [hmul]
  have havoid := ae_indep_strict_section_ne_const hX hZ hind hXatom hF hstrict 0
  filter_upwards [havoid] with ω hω
  intro heq
  apply hω
  have hsconv : (s : ℝ).toNNReal = sN := by
    apply NNReal.eq
    change ((s : ℝ).toNNReal : ℝ) = (s : ℝ)
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (Real.toNNReal_of_nonneg s.2.1)
  have htconv : (t : ℝ).toNNReal = tN := by
    apply NNReal.eq
    change ((t : ℝ).toNNReal : ℝ) = (t : ℝ)
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (Real.toNNReal_of_nonneg t.2.1)
  have hbridge : F (X ω, Z ω) =
      LISPowerLaw.bridgePath W hcont ω t - LISPowerLaw.bridgePath W hcont ω s := by
    simp [F, X, Z, LISPowerLaw.bridgePath, hsconv, htconv]
    rw [show (sN : ℝ) = (s : ℝ) by rfl, show (tN : ℝ) = (t : ℝ) by rfl]
    ring
  rw [hbridge]
  linarith

/-- The fixed-time inequality also holds under the Brownian bridge path law on `C(I, ℝ)`. -/
theorem ae_bridgePath_eval_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {s t : I} (hs₀ : 0 < (s : ℝ)) (ht₁ : (t : ℝ) < 1) (hst : s < t) :
    ∀ᵐ f ∂(Measure.map (fun ω => LISPowerLaw.bridgePath W hcont ω) P), f s ≠ f t := by
  have hpath := LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hraw := ae_brownianBridge_eval_ne hW hcont hs₀ ht₁ hst
  rw [ae_iff] at hraw ⊢
  have hset : MeasurableSet {f : C(I, ℝ) | ¬ f s ≠ f t} := by
    measurability
  have hraw' : P {ω | LISPowerLaw.bridgePath W hcont ω s =
      LISPowerLaw.bridgePath W hcont ω t} = 0 := by
    simpa only [not_ne_iff] using hraw
  calc
    Measure.map (fun ω => LISPowerLaw.bridgePath W hcont ω) P {f | ¬ f s ≠ f t} =
        P ((fun ω => LISPowerLaw.bridgePath W hcont ω) ⁻¹' {f | ¬ f s ≠ f t}) :=
      Measure.map_apply_of_aemeasurable hpath hset
    _ = 0 := by
      have hpre : (fun ω => LISPowerLaw.bridgePath W hcont ω) ⁻¹'
          {f : C(I, ℝ) | ¬ f s ≠ f t} =
          {ω | LISPowerLaw.bridgePath W hcont ω s =
            LISPowerLaw.bridgePath W hcont ω t} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_ne_iff]
      rw [hpre]
      exact hraw'

/-- Almost surely, a Brownian bridge path has a null set of equal-value time pairs. -/
theorem ae_brownianBridge_pairEqual_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, volume {p : I × I |
      LISPowerLaw.bridgePath W hcont ω p.1 = LISPowerLaw.bridgePath W hcont ω p.2} = 0 := by
  let μ : Measure C(I, ℝ) := Measure.map (fun ω => LISPowerLaw.bridgePath W hcont ω) P
  let S : Set (C(I, ℝ) × (I × I)) :=
    {z | z.1 z.2.1 ≠ z.1 z.2.2}
  have hS : MeasurableSet S := by
    have h₁ : Continuous fun z : C(I, ℝ) × (I × I) => z.1 z.2.1 :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h₂ : Continuous fun z : C(I, ℝ) × (I × I) => z.1 z.2.2 :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (isClosed_eq h₁ h₂).measurableSet.compl
  have hsections : ∀ᵐ p : I × I ∂(volume : Measure (I × I)),
      ∀ᵐ f ∂μ, f p.1 ≠ f p.2 := by
    filter_upwards [ae_pair_interior_ne] with p hp
    by_cases hpt : p.1 < p.2
    · exact ae_bridgePath_eval_ne hW hcont hp.1 hp.2.2.2.1 hpt
    · have htp : p.2 < p.1 :=
        lt_of_le_of_ne (le_of_not_gt hpt) (Ne.symm hp.2.2.2.2)
      have htp' := ae_bridgePath_eval_ne hW hcont hp.2.2.1 hp.2.1 htp
      have hrev := htp'
      filter_upwards [hrev] with f hf
      exact hf.symm
  have hsections' : ∀ᵐ f ∂μ,
      ∀ᵐ p : I × I ∂(volume : Measure (I × I)), f p.1 ≠ f p.2 :=
    (Measure.ae_ae_comm hS).2 hsections
  have hnull : ∀ᵐ f ∂μ, volume {p : I × I | f p.1 = f p.2} = 0 := by
    filter_upwards [hsections'] with f hf
    have hf' : ∀ᵐ p : I × I ∂(volume : Measure (I × I)),
        p ∉ {p : I × I | f p.1 = f p.2} := by
      filter_upwards [hf] with p hp
      intro heq
      exact hp heq
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using (ae_iff).mp hf'
  let A : Set C(I, ℝ) :=
    {f | volume {p : I × I | f p.1 = f p.2} ≠ 0}
  have hA : MeasurableSet A := by
    exact (measurableSet_preimage measurable_volume_pairEqual
      (measurableSet_singleton (0 : ℝ≥0∞))).compl
  have hμA : μ A = 0 := by
    rw [← ae_iff]
    filter_upwards [hnull] with f hf
    simpa [A] using hf
  have hpath := LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  rw [ae_iff]
  change P {ω | LISPowerLaw.bridgePath W hcont ω ∈ A} = 0
  calc
    P {ω | LISPowerLaw.bridgePath W hcont ω ∈ A} = μ A := by
      change P ((fun ω => LISPowerLaw.bridgePath W hcont ω) ⁻¹' A) =
        (Measure.map (fun ω => LISPowerLaw.bridgePath W hcont ω) P) A
      exact (Measure.map_apply_of_aemeasurable hpath hA).symm
    _ = 0 := hμA

/-- A cyclic rotation of a continuous path preserves nullity of the equal-value pair set. -/
theorem volume_pairEqual_rotate_eq_zero (f : C(I, ℝ)) (τ : I)
    (hpair : volume {p : I × I | f p.1 = f p.2} = 0) :
    volume {p : I × I |
      f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.1) =
        f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.2)} = 0 := by
  let E : Set (I × I) := {p | f p.1 = f p.2}
  have hE : MeasurableSet E := by measurability
  have hsections : ∀ᵐ s : I ∂(volume : Measure I),
      volume {t : I | f s = f t} = 0 := by
    have hprod : (volume : Measure I).prod volume E = 0 := by
      rw [← Measure.volume_eq_prod I I]
      exact hpair
    have hsections' := (Measure.measure_prod_null hE).mp hprod
    filter_upwards [hsections'] with s hs
    simpa [E] using hs
  have hsectionMeas : Measurable fun s : I => volume {t : I | f s = f t} := by
    have hsec : (fun s : I => volume {t : I | f s = f t}) =
        fun s => volume ((fun t : I => (s, t)) ⁻¹' E) := by
      funext s
      rfl
    rw [hsec]
    exact measurable_measure_prodMk_left hE
  let N : Set I := {s | volume {t : I | f s = f t} ≠ 0}
  have hN : MeasurableSet N :=
    measurableSet_preimage hsectionMeas (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hNzero : volume N = 0 := by
    rw [← ae_iff]
    filter_upwards [hsections] with s hs
    simpa [N] using hs
  have hrotGood : ∀ᵐ s : I ∂(volume : Measure I),
      LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ s ∉ N := by
    exact measure_eq_zero_iff_ae_notMem.mp (volume_rotate_preimage_eq_zero hN hNzero τ)
  have hrotMeas : Measurable fun t : I =>
      LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t := by
    simp only [LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
    measurability
  have hrotEq : MeasurableSet {p : I × I |
      f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.1) =
        f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.2)} := by
    exact measurableSet_eq_fun
      ((f.continuous.measurable.comp hrotMeas).comp measurable_fst)
      ((f.continuous.measurable.comp hrotMeas).comp measurable_snd)
  have hprodzero : (volume : Measure I).prod volume
      {p : I × I | f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.1) =
        f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.2)} = 0 := by
    rw [Measure.measure_prod_null hrotEq]
    filter_upwards [hrotGood] with s hs
    have hlevel : volume {u : I |
        f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ s) = f u} = 0 := by
      by_contra hn
      exact hs (by simpa [N] using hn)
    have hpre := volume_rotate_preimage_eq_zero (by measurability) hlevel τ
    have hsection : Prod.mk s ⁻¹'
        {p : I × I | f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.1) =
          f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.2)} =
        {t : I | f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ s) =
          f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t)} := by
      ext t
      rfl
    rw [hsection]
    simpa [LISPowerLaw.Proofs.Regularity.rotateUnitInterval,
      Set.mem_ofPred_eq] using hpre
  rw [Measure.volume_eq_prod I I]
  exact hprodzero

/-- The Vervaat transform preserves nullity of the equal-value pair set. -/
theorem volume_pairEqual_vervaat_eq_zero (f : C(I, ℝ))
    (hpair : volume {p : I × I | f p.1 = f p.2} = 0) :
    volume {p : I × I |
      LISPowerLaw.vervaat f p.1 = LISPowerLaw.vervaat f p.2} = 0 := by
  let τ : I := LISPowerLaw.firstArgmin f
  have hrotate := volume_pairEqual_rotate_eq_zero f τ hpair
  have hset : {p : I × I | LISPowerLaw.vervaat f p.1 = LISPowerLaw.vervaat f p.2} =
      {p : I × I | f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.1) =
        f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ p.2)} := by
    have hrot (t : I) : LISPowerLaw.Proofs.Regularity.rotateUnitInterval τ t =
        Set.projIcc 0 1 zero_le_one (Int.fract ((τ : ℝ) + (t : ℝ))) := by
      rfl
    ext p
    simp only [Set.mem_ofPred_eq, LISPowerLaw.vervaat]
    rw [hrot p.1, hrot p.2]
    simp [τ, sub_left_inj]
  rw [hset]
  exact hrotate

/-- Almost every Vervaat transform of a Brownian bridge has a null equal-value pair set. -/
theorem ae_vervaat_brownianBridge_pairEqual_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, volume {p : I × I |
      LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω) p.1 =
        LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω) p.2} = 0 := by
  filter_upwards [ae_brownianBridge_pairEqual_null hW hcont] with ω hpair
  exact volume_pairEqual_vervaat_eq_zero (LISPowerLaw.bridgePath W hcont ω) hpair

/-- Almost surely, every level set of an excursion has zero volume. In particular this holds at
the height of every local minimum. -/
theorem ae_volume_levelSet_localMin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, IsLocalMin (fun t : I => e ω t) m →
      volume {t : I | e ω t = e ω m} = 0 := by
  rcases he with ⟨Ω', mΩ', P', W, hcont, hP, hP', hW, he_raw, hv_raw, hlaw⟩
  let V : Ω' → I → ℝ := fun ω =>
    LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω)
  have hVcont : ∀ᵐ ω ∂P', Continuous (V ω) := by
    simpa [V] using ae_continuous_vervaat_bridge hW hcont
  have hVpair : ∀ᵐ ω ∂P', volume {p : I × I | V ω p.1 = V ω p.2} = 0 := by
    simpa [V] using ae_vervaat_brownianBridge_pairEqual_null hW hcont
  obtain ⟨v, hv, hvEq⟩ := exists_measurable_continuous_path_version hv_raw hVcont
  have hVgood : ∀ᵐ ω ∂P', volume {p : I × I | v ω p.1 = v ω p.2} = 0 := by
    filter_upwards [hVpair, hVcont, hvEq] with ω hpair hcontω heqω
    let Vc : C(I, ℝ) := ⟨V ω, hcontω⟩
    have hpath : v ω = Vc := by
      apply ContinuousMap.ext
      intro t
      exact congrFun heqω t
    have hpair' : volume {p : I × I | Vc p.1 = Vc p.2} = 0 := by
      simpa [Vc] using hpair
    simpa [hpath] using hpair'
  have heC : Measurable e := measurable_continuous_sample he_meas
  have hrawlaw : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω => (v ω : I → ℝ)) := by
    calc
      P.map (fun ω => (e ω : I → ℝ)) = P'.map V := hlaw
      _ = P'.map (fun ω => (v ω : I → ℝ)) :=
        Measure.map_congr (Filter.EventuallyEq.symm hvEq)
  have heqLaw := @map_eq_of_raw_path_map_eq Ω Ω' inferInstance mΩ' P P' hP hP'
    e v heC.aemeasurable hv.aemeasurable hrawlaw
  let A : Set C(I, ℝ) := {f | volume {p : I × I | f p.1 = f p.2} ≠ 0}
  have hA : MeasurableSet A := by
    exact (measurableSet_preimage measurable_volume_pairEqual
      (measurableSet_singleton (0 : ℝ≥0∞))).compl
  have hzero : P' {ω | v ω ∈ A} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hVgood] with ω hω
    simpa [A] using hω
  have htrans := ae_not_mem_of_map_eq_of_measure_zero
    heC.aemeasurable hv.aemeasurable heqLaw hA hzero
  filter_upwards [htrans] with ω hω
  have hpair : volume {p : I × I | e ω p.1 = e ω p.2} = 0 := by
    simpa [A] using hω
  intro m _hmin
  exact volume_levelSet_eq_zero_of_pair_eq_zero (e ω) hpair (e ω m)

end LISPowerLaw.Proofs.ExcursionRegularity

end
