module

public import LISPowerLaw.Proofs.Regularity.BrownianAtoms

/-! Atomless independent translations avoid every fixed level.  This is the probabilistic
ingredient used when a Brownian gap increment translates one interval minimum relative to another.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LISPowerLaw.Proofs.Regularity

/-- An atomless random variable, independent of a second random variable, remains atomless after
adding the second variable. -/
theorem ae_indep_sum_ne_const_of_atomless {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hXatom : NullSingletonClass (Measure.map X P)) (c : ℝ) :
    ∀ᵐ ω ∂P, X ω + Y ω ≠ c := by
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≠ c} := by measurability
  have hsections : ∀ᵐ y ∂(Measure.map Y P),
      ∀ᵐ x ∂(Measure.map X P), x + y ≠ c := by
    filter_upwards [] with y
    have hx : ∀ᵐ x ∂(Measure.map X P), x ≠ c - y := by
      rw [ae_iff]
      simp [hXatom.measure_singleton]
    filter_upwards [hx] with x hx
    intro heq
    apply hx
    linarith
  have hsections' : ∀ᵐ x ∂(Measure.map X P),
      ∀ᵐ y ∂(Measure.map Y P), x + y ≠ c := (Measure.ae_ae_comm hset).2 hsections
  have hprod : ∀ᵐ z ∂(Measure.map X P).prod (Measure.map Y P),
      z.1 + z.2 ≠ c := (Measure.ae_prod_iff_ae_ae hset).2 hsections'
  have hpair : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.prodMk hY
  have heqset : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 = c} := by
    convert hset.compl using 1
    ext z
    simp
  have hmapzero : Measure.map (fun ω => (X ω, Y ω)) P
      {z : ℝ × ℝ | z.1 + z.2 = c} = 0 := by
    calc
      Measure.map (fun ω => (X ω, Y ω)) P {z | z.1 + z.2 = c} =
          (Measure.map X P).prod (Measure.map Y P) {z | ¬ z.1 + z.2 ≠ c} := by
        rw [hXY.map_prod_eq_prod_map_map hX hY]
        congr 1
        ext z
        simp
      _ = 0 := ae_iff.mp hprod
  rw [ae_iff]
  have hpre : P ((fun ω => (X ω, Y ω)) ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = c}) = 0 :=
    (Measure.map_apply_of_aemeasurable hpair heqset).symm.trans hmapzero
  convert hpre using 1
  congr 1
  ext ω
  simp

/-- A measurable function that is strictly monotone in an independent atomless coordinate avoids
every fixed level almost surely. This applies to the minimum difference after the affine gap-shift
decomposition. -/
theorem ae_indep_strict_section_ne_const {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Z : Ω → β}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P)
    (hXatom : NullSingletonClass (Measure.map X P)) {F : ℝ × β → ℝ}
    (hF : Measurable F) (hstrict : ∀ z, StrictMono (fun x => F (x, z))) (c : ℝ) :
    ∀ᵐ ω ∂P, F (X ω, Z ω) ≠ c := by
  let μ := Measure.map X P
  let ν := Measure.map Z P
  have heqset : MeasurableSet {p : ℝ × β | F p = c} :=
    measurableSet_eq_fun (hF.comp measurable_id) measurable_const
  have hset : MeasurableSet {p : ℝ × β | F p ≠ c} := by
    convert heqset.compl using 1
  have hsections : ∀ᵐ z ∂ν, ∀ᵐ x ∂μ, F (x, z) ≠ c := by
    filter_upwards [] with z
    have hzero : μ {x | F (x, z) = c} = 0 := by
      by_cases hex : ∃ x, F (x, z) = c
      · obtain ⟨x₀, hx₀⟩ := hex
        have hsub : {x | F (x, z) = c} ⊆ {x₀} := by
          intro x hx
          exact Set.mem_singleton_iff.mpr ((hstrict z).injective (hx.trans hx₀.symm))
        exact measure_mono_null hsub (by simp [μ, hXatom.measure_singleton])
      · have hempty : {x | F (x, z) = c} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hx => hex ⟨x, hx⟩
        simp [hempty]
    rw [ae_iff]
    simpa only [not_ne_iff] using hzero
  have hsections' : ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, F (x, z) ≠ c :=
    (Measure.ae_ae_comm hset).2 hsections
  have hprod : ∀ᵐ p ∂μ.prod ν, F p ≠ c :=
    (Measure.ae_prod_iff_ae_ae hset).2 hsections'
  have hpair : AEMeasurable (fun ω => (X ω, Z ω)) P := hX.prodMk hZ
  have hmapzero : Measure.map (fun ω => (X ω, Z ω)) P
      {p : ℝ × β | F p = c} = 0 := by
    calc
      Measure.map (fun ω => (X ω, Z ω)) P {p | F p = c} = μ.prod ν {p | ¬ F p ≠ c} := by
        rw [hXZ.map_prod_eq_prod_map_map hX hZ]
        congr 1
        ext p
        simp
      _ = 0 := ae_iff.mp hprod
  rw [ae_iff]
  have hpre : P ((fun ω => (X ω, Z ω)) ⁻¹' {p : ℝ × β | F p = c}) = 0 :=
    (Measure.map_apply_of_aemeasurable hpair heqset).symm.trans hmapzero
  convert hpre using 1
  congr 1
  ext ω
  simp
/-- The Brownian increment across a gap is uncorrelated with both the path before the gap and
increments after the gap. This is the covariance calculation for the residual-path independence
step in the bridge minima argument. -/
theorem brownian_gap_increment_uncorrelated_residual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {s b c u : ℝ≥0} (hsb : s ≤ b) (hbc : b < c) (hcu : c ≤ u) :
    cov[(fun ω => W c ω - W b ω), W s; P] = 0 ∧
      cov[(fun ω => W c ω - W b ω), (fun ω => W u ω - W c ω); P] = 0 := by
  let hpre := hW.toIsPreBrownianReal
  have hmem (t : ℝ≥0) : MemLp (W t) 2 P :=
    hpre.isGaussianProcess.hasGaussianLaw_eval t |>.memLp_two
  constructor
  · change cov[W c - W b, W s; P] = 0
    rw [covariance_sub_left (hmem c) (hmem b) (hmem s), hpre.covariance_eval,
      hpre.covariance_eval]
    rw [min_eq_right (hsb.trans (le_of_lt hbc)), min_eq_right hsb]
    simp
  · change cov[W c - W b, W u - W c; P] = 0
    rw [covariance_sub_sub (hmem c) (hmem b) (hmem u) (hmem c),
      hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval]
    simp only [min_eq_left hcu, min_self,
      min_eq_left (le_trans (le_of_lt hbc) hcu), min_eq_left (le_of_lt hbc)]
    ring

/-- The increment across a nonempty gap is independent of the whole family consisting of the
Brownian path up to the left endpoint and the future increments after the right endpoint. -/
theorem brownian_gap_increment_indep_residual_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {b c : ℝ≥0} (hbc : b < c) :
    IndepFun (fun ω => W c ω - W b ω)
      (fun ω (i : Set.Iic b ⊕ Set.Ici c) =>
        Sum.elim (fun s : Set.Iic b => W s.1) (fun t : Set.Ici c => W t.1 - W c) i ω) P := by
  let X : Unit → Ω → ℝ := fun _ ω => W c ω - W b ω
  let R : (Set.Iic b ⊕ Set.Ici c) → Ω → ℝ :=
    Sum.elim (fun s : Set.Iic b => W s.1) (fun t : Set.Ici c => W t.1 - W c)
  let H : Sum Unit (Set.Iic b ⊕ Set.Ici c) → Ω → ℝ := Sum.elim X R
  let hpre := hW.toIsPreBrownianReal
  have hjoint : IsGaussianProcess H P := by
    apply hpre.isGaussianProcess.of_isGaussianProcess
    intro i
    cases i with
    | inl j =>
        let I : Finset ℝ≥0 := {b, c}
        refine ⟨I, {
          toFun := fun z => z ⟨c, by simp [I]⟩ - z ⟨b, by simp [I]⟩
          map_add' := by intro z w; simp; abel
          map_smul' := by intro a z; simp; ring }, ?_⟩
        intro ω
        simp [H, X, I]
    | inr j =>
        cases j with
        | inl s =>
            let I : Finset ℝ≥0 := {s.1}
            refine ⟨I, {
              toFun := fun z => z ⟨s.1, by simp [I]⟩
              map_add' := by intro z w; simp
              map_smul' := by intro a z; simp }, ?_⟩
            intro ω
            simp [H, R, I]
        | inr t =>
            let I : Finset ℝ≥0 := {t.1, c}
            refine ⟨I, {
              toFun := fun z => z ⟨t.1, by simp [I]⟩ - z ⟨c, by simp [I]⟩
              map_add' := by intro z w; simp; abel
              map_smul' := by intro a z; simp; ring }, ?_⟩
            intro ω
            simp [H, R, I]
  have hmX (i : Unit) : AEMeasurable (X i) P := by
    simp only [X]
    exact (hpre.aemeasurable c).sub (hpre.aemeasurable b)
  have hmR (i : Set.Iic b ⊕ Set.Ici c) : AEMeasurable (R i) P := by
    cases i with
    | inl s =>
        simp only [R, Sum.elim_inl]
        exact hpre.aemeasurable s.1
    | inr t =>
        simp only [R, Sum.elim_inr]
        exact (hpre.aemeasurable t.1).sub (hpre.aemeasurable c)
  have hcov : ∀ i j, cov[X i, R j; P] = 0 := by
    intro i j
    cases j with
    | inl s =>
        simpa [X, R] using
          (brownian_gap_increment_uncorrelated_residual hW (s := s.1) (b := b) (c := c)
            (u := c) s.2 hbc (le_rfl)).1
    | inr t =>
        change cov[(fun ω => W c ω - W b ω), (fun ω => W t.1 ω - W c ω); P] = 0
        exact (brownian_gap_increment_uncorrelated_residual hW (s := b) (b := b) (c := c)
          (u := t.1) (le_rfl) hbc t.2).2
  have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero hjoint hmX hmR hcov
  have hind' := hind.comp (measurable_pi_apply ()) measurable_id
  have hind'' : IndepFun (fun ω => X () ω) (fun ω i => R i ω) P := by
    change IndepFun (fun ω => X PUnit.unit ω) (fun ω i => R i ω) P at hind'
    exact hind'
  simpa [X, R] using hind''

/-- Evaluation measurability lets coordinate-process independence descend to independence of
continuous-path-valued random variables. The Borel structure on continuous maps is generated by
their evaluations, so it is enough that every path evaluation is measurable from the coordinate
process. -/
theorem indepFun_continuousMap_pair_of_eval {Ω ι K₁ K₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι] {P : Measure Ω}
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [SecondCountableTopology K₁] [LocallyCompactSpace K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [SecondCountableTopology K₂] [LocallyCompactSpace K₂]
    {X : Ω → ℝ} {Y : Ω → ι → ℝ}
    (hXY : IndepFun X (fun ω i => Y ω i) P)
    {Z : Ω → C(K₁, ℝ) × C(K₂, ℝ)}
    (h₁ : ∀ s, Measurable[MeasurableSpace.comap (fun ω i => Y ω i) inferInstance]
      (fun ω => (Z ω).1 s))
    (h₂ : ∀ t, Measurable[MeasurableSpace.comap (fun ω i => Y ω i) inferInstance]
      (fun ω => (Z ω).2 t)) :
    IndepFun X Z P := by
  rw [IndepFun_iff_Indep] at hXY ⊢
  apply indep_of_indep_of_le_right hXY
  change MeasurableSpace.comap (fun ω => ((Z ω).1, (Z ω).2)) _ ≤ _
  change ((inferInstance : MeasurableSpace C(K₁, ℝ)).prod
      (inferInstance : MeasurableSpace C(K₂, ℝ))).comap
      (fun ω => ((Z ω).1, (Z ω).2)) ≤ _
  rw [MeasurableSpace.comap_prodMk]
  apply sup_le
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup]
    apply iSup_le
    intro s
    simpa only [MeasurableSpace.comap_comp, Function.comp_def] using (h₁ s).comap_le
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    simpa only [MeasurableSpace.comap_comp, Function.comp_def] using (h₂ t).comap_le

/-- The two residual paths on separated time intervals, with the gap increment removed from the
Brownian bridge. -/
def brownianGapResidualIntervalPaths {Ω K₁ K₂ : Type*}
    [MeasurableSpace Ω]
    [TopologicalSpace K₁] [TopologicalSpace K₂] {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) (b c : ℝ≥0)
    (v₁ : K₁ → ℝ≥0) (v₂ : K₂ → ℝ≥0)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    Ω → C(K₁, ℝ) × C(K₂, ℝ) := fun ω => by
  let w : C(ℝ≥0, ℝ) := ⟨fun t => W t ω, hcont ω⟩
  let r : C(K₁, ℝ) := ⟨fun s => (v₁ s : ℝ), NNReal.continuous_coe.comp hv₁⟩
  let q : ℝ := W b ω + W 1 ω - W c ω
  let r₂ : C(K₂, ℝ) := ⟨fun t => (v₂ t : ℝ), NNReal.continuous_coe.comp hv₂⟩
  exact (w.comp ⟨v₁, hv₁⟩ - ContinuousMap.const K₁ q * r,
    ContinuousMap.const K₂ (W b ω) +
      (w.comp ⟨v₂, hv₂⟩ - ContinuousMap.const K₂ (W c ω)) -
        ContinuousMap.const K₂ q * r₂)

/-- The two residual paths on separated time intervals depend only on the Brownian path before
the gap and on increments after the gap. Consequently their continuous-map-valued pair is
independent of the increment across the gap. -/
theorem brownian_gap_residual_interval_paths_indep {Ω K₁ K₂ : Type*}
    [MeasurableSpace Ω]
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [SecondCountableTopology K₁] [LocallyCompactSpace K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [SecondCountableTopology K₂] [LocallyCompactSpace K₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c : ℝ≥0} (hbc : b < c) (hc1 : c ≤ 1)
    (v₁ : K₁ → ℝ≥0) (v₂ : K₂ → ℝ≥0)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (hv₁b : ∀ s, v₁ s ≤ b) (hv₂c : ∀ t, c ≤ v₂ t) :
    ∃ Z : Ω → C(K₁, ℝ) × C(K₂, ℝ),
      Z = brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ∧
        IndepFun (fun ω => W c ω - W b ω) Z P := by
  let idx : Set.Iic b ⊕ Set.Ici c → Ω → ℝ := fun i =>
    Sum.elim (fun s : Set.Iic b => W s.1) (fun t : Set.Ici c => W t.1 - W c) i
  let Z := brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂
  have hidxMeas : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
      (fun ω i => idx i ω) := Measurable.of_comap_le le_rfl
  have hidx : IndepFun (fun ω => W c ω - W b ω) (fun ω i => idx i ω) P := by
    simpa [idx] using brownian_gap_increment_indep_residual_process hW hbc
  have hZind : IndepFun (fun ω => W c ω - W b ω) Z P := by
    apply indepFun_continuousMap_pair_of_eval hidx
    · intro s
      have hb : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
          (fun ω => idx (Sum.inl ⟨b, le_rfl⟩) ω) := by
        exact (measurable_pi_apply (Sum.inl ⟨b, le_rfl⟩)).comp hidxMeas
      have hpost : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
          (fun ω => idx (Sum.inr ⟨1, hc1⟩) ω) := by
        exact (measurable_pi_apply (Sum.inr ⟨1, hc1⟩)).comp hidxMeas
      have hvs : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
          (fun ω => idx (Sum.inl ⟨v₁ s, hv₁b s⟩) ω) := by
        exact (measurable_pi_apply (Sum.inl ⟨v₁ s, hv₁b s⟩)).comp hidxMeas
      have heval : (fun ω => (Z ω).1 s) =
          (fun ω => idx (Sum.inl ⟨v₁ s, hv₁b s⟩) ω -
            (v₁ s : ℝ) * (idx (Sum.inl ⟨b, le_rfl⟩) ω + idx (Sum.inr ⟨1, hc1⟩) ω)) := by
        funext ω
        simp [Z, brownianGapResidualIntervalPaths, idx]
        ring
      rw [heval]
      exact hvs.sub (measurable_const.mul (hb.add hpost))
    · intro t
      have ht : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
          (fun ω => idx (Sum.inr ⟨v₂ t, hv₂c t⟩) ω) := by
        exact (measurable_pi_apply (Sum.inr ⟨v₂ t, hv₂c t⟩)).comp hidxMeas
      have hb : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
          (fun ω => idx (Sum.inl ⟨b, le_rfl⟩) ω) := by
        exact (measurable_pi_apply (Sum.inl ⟨b, le_rfl⟩)).comp hidxMeas
      have hpost : Measurable[MeasurableSpace.comap (fun ω i => idx i ω) inferInstance]
          (fun ω => idx (Sum.inr ⟨1, hc1⟩) ω) := by
        exact (measurable_pi_apply (Sum.inr ⟨1, hc1⟩)).comp hidxMeas
      have heval : (fun ω => (Z ω).2 t) =
          (fun ω => idx (Sum.inl ⟨b, le_rfl⟩) ω + idx (Sum.inr ⟨v₂ t, hv₂c t⟩) ω -
            (v₂ t : ℝ) * (idx (Sum.inl ⟨b, le_rfl⟩) ω + idx (Sum.inr ⟨1, hc1⟩) ω)) := by
        funext ω
        simp [Z, brownianGapResidualIntervalPaths, idx]
        ring
      rw [heval]
      exact (hb.add ht).sub (measurable_const.mul (hb.add hpost))
  exact ⟨Z, rfl, hZind⟩

/-- Coordinatewise a.e.-measurability and continuous sample paths give an a.e.-measurable
continuous-map-valued path on a compact second-countable space. -/
instance countablyGenerated_continuousPathSubtype_of_compact_secondCountable
    {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [SecondCountableTopology K] [LocallyCompactSpace K] :
    MeasurableSpace.CountablyGenerated {g : K → ℝ // Continuous g} := by
  let e : C(K, ℝ) ≃ᵐ {g : K → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun K ℝ
  have hC : MeasurableSpace.CountablyGenerated C(K, ℝ) := inferInstance
  have hcomap := MeasurableSpace.CountablyGenerated.comap e.symm
  rw [e.symm.measurableEmbedding.comap_eq] at hcomap
  exact hcomap

set_option linter.style.haveILetI false in
theorem aemeasurable_compact_continuous_path {Ω K : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]
    {X : Ω → K → ℝ}
    (hX : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (hcont : ∀ ω, Continuous (X ω)) :
    AEMeasurable (fun ω => (⟨X ω, hcont ω⟩ : C(K, ℝ))) P := by
  let e : C(K, ℝ) ≃ᵐ {g : K → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun K ℝ
  have hXnull : NullMeasurable X P := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply nullMeasurable_generateFrom
    rintro s ⟨t, A, hA, rfl⟩
    exact (hX t).nullMeasurable hA
  have hXae : AEMeasurable X P := by
    letI : MeasurableSpace.CountablyGenerated {g : K → ℝ // Continuous g} :=
      countablyGenerated_continuousPathSubtype_of_compact_secondCountable
    exact hXnull.aemeasurable_of_aerange (t := {g | Continuous g}) (by
      filter_upwards [] with ω
      exact hcont ω)
  let XT : Ω → {g : K → ℝ // Continuous g} := fun ω => ⟨X ω, hcont ω⟩
  have hXT : AEMeasurable XT P := hXae.subtype_mk
    (s := {g | Continuous g}) (hfs := fun ω => hcont ω)
  have heq : (fun ω => e.symm (XT ω)) =
      (fun ω => (⟨X ω, hcont ω⟩ : C(K, ℝ))) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    change ((MeasurableEquiv.continuousMapToFun K ℝ).symm
      ⟨X ω, hcont ω⟩) t = X ω t
    rw [MeasurableEquiv.symm_continuousMapToFun_apply]
    rfl
  rw [← heq]
  exact e.symm.measurable.comp_aemeasurable hXT

/-- The pair of residual interval paths is a.e. measurable as a continuous-map-valued random
variable, since its coordinates are Brownian coordinate variables and every sample path is
continuous. -/
theorem aemeasurable_brownian_gap_residual_interval_paths {Ω K₁ K₂ : Type*}
    [MeasurableSpace Ω]
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [CompactSpace K₁] [SecondCountableTopology K₁] [LocallyCompactSpace K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [CompactSpace K₂] [SecondCountableTopology K₂] [LocallyCompactSpace K₂]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c : ℝ≥0} (v₁ : K₁ → ℝ≥0) (v₂ : K₂ → ℝ≥0)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    AEMeasurable (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂) P := by
  let X₁ : Ω → K₁ → ℝ := fun ω s => W (v₁ s) ω -
    (v₁ s : ℝ) * (W b ω + (W 1 ω - W c ω))
  let X₂ : Ω → K₂ → ℝ := fun ω t => W b ω + (W (v₂ t) ω - W c ω) -
    (v₂ t : ℝ) * (W b ω + (W 1 ω - W c ω))
  have hX₁ : ∀ s, AEMeasurable (fun ω => X₁ ω s) P := by
    intro s
    dsimp [X₁]
    exact (hW.aemeasurable (v₁ s)).sub
      (aemeasurable_const.mul ((hW.aemeasurable b).add
        ((hW.aemeasurable 1).sub (hW.aemeasurable c))))
  have hX₂ : ∀ t, AEMeasurable (fun ω => X₂ ω t) P := by
    intro t
    dsimp [X₂]
    exact ((hW.aemeasurable b).add
      ((hW.aemeasurable (v₂ t)).sub (hW.aemeasurable c))).sub
      (aemeasurable_const.mul ((hW.aemeasurable b).add
        ((hW.aemeasurable 1).sub (hW.aemeasurable c))))
  have hcont₁ : ∀ ω, Continuous (X₁ ω) := by
    intro ω
    dsimp [X₁]
    let q : ℝ := W b ω + (W 1 ω - W c ω)
    exact (((hcont ω).comp hv₁).sub
      ((continuous_const : Continuous fun _ : K₁ => q).mul
        (NNReal.continuous_coe.comp hv₁))).congr fun s => by
        simp [q]
        ring
  have hcont₂ : ∀ ω, Continuous (X₂ ω) := by
    intro ω
    dsimp [X₂]
    let q : ℝ := W b ω + (W 1 ω - W c ω)
    exact ((((continuous_const : Continuous fun _ : K₂ => W b ω).add
      ((hcont ω).comp hv₂)).sub
        (continuous_const : Continuous fun _ : K₂ => W c ω)).sub
      ((continuous_const : Continuous fun _ : K₂ => q).mul
        (NNReal.continuous_coe.comp hv₂))).congr fun t => by
        simp [q]
        ring
  have hpath₁ := aemeasurable_compact_continuous_path hX₁ hcont₁
  have hpath₂ := aemeasurable_compact_continuous_path hX₂ hcont₂
  have heq₁ : (fun ω => (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1) =
      (fun ω => (⟨X₁ ω, hcont₁ ω⟩ : C(K₁, ℝ))) := by
    funext ω
    apply ContinuousMap.ext
    intro s
    simp [X₁, brownianGapResidualIntervalPaths]
    ring
  have heq₂ : (fun ω => (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2) =
      (fun ω => (⟨X₂ ω, hcont₂ ω⟩ : C(K₂, ℝ))) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp [X₂, brownianGapResidualIntervalPaths]
    ring
  change AEMeasurable (fun ω =>
    ((brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1,
      (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2)) P
  rw [show (fun ω =>
      ((brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1,
        (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2)) =
      (fun ω => ((⟨X₁ ω, hcont₁ ω⟩ : C(K₁, ℝ)),
        (⟨X₂ ω, hcont₂ ω⟩ : C(K₂, ℝ)))) by
      funext ω
      exact Prod.ext (congrFun heq₁ ω) (congrFun heq₂ ω)]
  exact hpath₁.prodMk hpath₂

/-- Any measurable statistic of the pre-gap path and post-gap increments is independent of the
Brownian increment across the gap. -/
theorem brownian_gap_increment_indep_residual_statistic {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {b c : ℝ≥0} (hbc : b < c)
    (φ : (Set.Iic b ⊕ Set.Ici c → ℝ) → β) (hφ : Measurable φ) :
    IndepFun (fun ω => W c ω - W b ω)
      (fun ω => φ (fun i =>
        Sum.elim (fun s : Set.Iic b => W s.1) (fun t : Set.Ici c => W t.1 - W c) i ω)) P := by
  have hind := brownian_gap_increment_indep_residual_process hW hbc
  exact hind.comp measurable_id hφ

/-- The minimum value of a continuous real-valued function on a compact separable space is a
measurable function of the continuous map. This is the measurability input for interval minima. -/
theorem measurable_continuousMap_iInf {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [TopologicalSpace.SeparableSpace K] [CompactSpace K] [Nonempty K] :
    Measurable (fun f : C(K, ℝ) => sInf (Set.range f)) := by
  apply measurable_of_Iio
  intro c
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense K
  have hpre : (fun f : C(K, ℝ) => sInf (Set.range f)) ⁻¹' Set.Iio c =
      ⋃ q ∈ D, {f : C(K, ℝ) | f q < c} := by
    ext f
    obtain ⟨x, hx, hxmin⟩ := isCompact_univ.exists_isMinOn
      Set.univ_nonempty f.continuous.continuousOn
    have hBdd : BddBelow (Set.range f) := by
      refine ⟨f x, ?_⟩
      rintro y ⟨z, rfl⟩
      exact hxmin (Set.mem_univ z)
    constructor
    · intro hfc
      obtain ⟨v, ⟨y, rfl⟩, hyc⟩ := (csInf_lt_iff hBdd ⟨f x, Set.mem_range_self x⟩).mp hfc
      have hopen : IsOpen {y : K | f y < c} := isOpen_lt f.continuous continuous_const
      obtain ⟨q, hqD, hqopen⟩ := hDdense.exists_mem_open hopen ⟨y, hyc⟩
      exact Set.mem_iUnion₂.2 ⟨q, hqD, hqopen⟩
    · intro h
      obtain ⟨q, hqD, hq⟩ := Set.mem_iUnion₂.1 h
      exact lt_of_le_of_lt (csInf_le hBdd (Set.mem_range_self q)) hq
  rw [hpre]
  apply MeasurableSet.biUnion hDcount
  intro q hq
  have heval : Measurable (fun f : C(K, ℝ) => f q) := (continuous_eval_const q).measurable
  exact heval measurableSet_Iio

/-- The infimum of the range of a continuous function on a compact nonempty space is its value at
any point that realizes the minimum. -/
theorem sInf_range_eq_of_isMinOn {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] (f : C(K, ℝ)) {m : K} (hm : IsMinOn f Set.univ m) :
    sInf (Set.range f) = f m := by
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨f m, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hm (Set.mem_univ x)
  apply le_antisymm
  · exact csInf_le hbdd (Set.mem_range_self m)
  · apply le_csInf (Set.range_nonempty f)
    rintro y ⟨x, rfl⟩
    exact hm (Set.mem_univ x)

/-- The difference of the two affine-shifted interval minima as a function of the shift and the
two residual continuous paths. `τ₁` and `τ₂` record the time coordinate on each interval. -/
noncomputable def affineIntervalMinimumDifference {K₁ K₂ : Type*}
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    (τ₁ : C(K₁, ℝ)) (τ₂ : C(K₂, ℝ))
    (p : ℝ × (C(K₁, ℝ) × C(K₂, ℝ))) : ℝ :=
  sInf (Set.range (p.2.2 + ContinuousMap.const K₂ p.1 * ((1 : C(K₂, ℝ)) - τ₂))) -
    sInf (Set.range (p.2.1 - ContinuousMap.const K₁ p.1 * τ₁))

/-- The affine-shifted interval-minimum difference is measurable in all its inputs. -/
theorem measurable_affineIntervalMinimumDifference {K₁ K₂ : Type*}
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [TopologicalSpace.SeparableSpace K₁] [CompactSpace K₁] [Nonempty K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [TopologicalSpace.SeparableSpace K₂] [CompactSpace K₂] [Nonempty K₂]
    [OpensMeasurableSpace (ℝ × (C(K₁, ℝ) × C(K₂, ℝ)))]
    (τ₁ : C(K₁, ℝ)) (τ₂ : C(K₂, ℝ)) :
    Measurable (affineIntervalMinimumDifference τ₁ τ₂) := by
  let later : ℝ × (C(K₁, ℝ) × C(K₂, ℝ)) → C(K₂, ℝ) := fun p =>
    p.2.2 + ContinuousMap.const K₂ p.1 * ((1 : C(K₂, ℝ)) - τ₂)
  let earlier : ℝ × (C(K₁, ℝ) × C(K₂, ℝ)) → C(K₁, ℝ) := fun p =>
    p.2.1 - ContinuousMap.const K₁ p.1 * τ₁
  have hlater : Continuous later := by fun_prop
  have hearler : Continuous earlier := by fun_prop
  have hL : Measurable (fun p => sInf (Set.range (later p))) :=
    measurable_continuousMap_iInf.comp hlater.measurable
  have hE : Measurable (fun p => sInf (Set.range (earlier p))) :=
    measurable_continuousMap_iInf.comp hearler.measurable
  change Measurable (fun p => sInf (Set.range (later p)) - sInf (Set.range (earlier p)))
  exact hL.sub hE

/-- For fixed residual paths, the affine interval-minimum difference is strictly increasing in
the gap variable under the interval separation bound. -/
theorem affineIntervalMinimumDifference_strictMono {K₁ K₂ : Type*}
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁] [CompactSpace K₁] [Nonempty K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂] [CompactSpace K₂] [Nonempty K₂]
    (τ₁ : C(K₁, ℝ)) (τ₂ : C(K₂, ℝ)) {a d : ℝ}
    (hτ₁ : ∀ s, a ≤ τ₁ s) (hτ₂ : ∀ t, τ₂ t ≤ d) (hgap : d - a < 1)
    (f : C(K₁, ℝ)) (g : C(K₂, ℝ)) :
    StrictMono (fun x => affineIntervalMinimumDifference τ₁ τ₂ (x, (f, g))) := by
  intro x y hxy
  let Fx : C(K₁, ℝ) := f - ContinuousMap.const K₁ x * τ₁
  let Fy : C(K₁, ℝ) := f - ContinuousMap.const K₁ y * τ₁
  let Gx : C(K₂, ℝ) := g + ContinuousMap.const K₂ x * ((1 : C(K₂, ℝ)) - τ₂)
  let Gy : C(K₂, ℝ) := g + ContinuousMap.const K₂ y * ((1 : C(K₂, ℝ)) - τ₂)
  let Ax := sInf (Set.range Fx)
  let Ay := sInf (Set.range Fy)
  let Bx := sInf (Set.range Gx)
  let By := sInf (Set.range Gy)
  obtain ⟨sx, _, hsxmin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty Fx.continuous.continuousOn
  obtain ⟨sy, _, hsymin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty Fy.continuous.continuousOn
  obtain ⟨tx, _, htxmin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty Gx.continuous.continuousOn
  obtain ⟨ty, _, htymin⟩ := isCompact_univ.exists_isMinOn
    Set.univ_nonempty Gy.continuous.continuousOn
  have hAxEq : Ax = Fx sx := sInf_range_eq_of_isMinOn Fx hsxmin
  have hAyEq : Ay = Fy sy := sInf_range_eq_of_isMinOn Fy hsymin
  have hBxEq : Bx = Gx tx := sInf_range_eq_of_isMinOn Gx htxmin
  have hByEq : By = Gy ty := sInf_range_eq_of_isMinOn Gy htymin
  have hAx_attained : ∃ s ∈ Set.univ, f s - x * τ₁ s = Ax := by
    refine ⟨sx, Set.mem_univ _, ?_⟩
    rw [hAxEq]
    simp [Fx]
  have hAy : ∀ s ∈ Set.univ, Ay ≤ f s - y * τ₁ s := by
    intro s _
    calc
      Ay = Fy sy := hAyEq
      _ ≤ Fy s := hsymin (Set.mem_univ s)
      _ = f s - y * τ₁ s := by simp [Fy]
  have hBx : ∀ t ∈ Set.univ, Bx ≤ g t + x * (1 - τ₂ t) := by
    intro t _
    calc
      Bx = Gx tx := hBxEq
      _ ≤ Gx t := htxmin (Set.mem_univ t)
      _ = g t + x * (1 - τ₂ t) := by simp [Gx]
  have hBy_attained : ∃ t ∈ Set.univ, g t + y * (1 - τ₂ t) = By := by
    refine ⟨ty, Set.mem_univ _, ?_⟩
    rw [hByEq]
    simp [Gy]
  obtain ⟨sx, hsx, hsxval⟩ := hAx_attained
  obtain ⟨ty, hty, htyval⟩ := hBy_attained
  have hAy_bound : Ay ≤ Ax - (y - x) * a := by
    calc
      Ay ≤ f sx - y * τ₁ sx := hAy sx hsx
      _ = Ax - (y - x) * τ₁ sx := by rw [← hsxval]; ring
      _ ≤ Ax - (y - x) * a := by nlinarith [hxy, hτ₁ sx]
  have hBy_bound : Bx + (y - x) * (1 - d) ≤ By := by
    calc
      Bx + (y - x) * (1 - d) ≤ Bx + (y - x) * (1 - τ₂ ty) := by
        nlinarith [hxy, hτ₂ ty]
      _ ≤ g ty + x * (1 - τ₂ ty) + (y - x) * (1 - τ₂ ty) := by nlinarith [hBx ty hty]
      _ = By := by rw [← htyval]; ring
  have hcoef : 0 < 1 - d + a := by linarith [hgap]
  have hstrict : Bx - Ax < By - Ay := by
    nlinarith [hxy, mul_pos (sub_pos.mpr hxy) hcoef]
  simpa [affineIntervalMinimumDifference, Ax, Ay, Bx, By, Fx, Fy, Gx, Gy] using hstrict

/-- If an atomless gap variable is independent of the two residual interval paths, their bridge
minima cannot tie. This is the conditional distinct-minima step before constructing the residual
path-valued random variable from Brownian coordinates. -/
theorem ae_affineIntervalMinimumDifference_ne_zero {Ω K₁ K₂ : Type*}
    [MeasurableSpace Ω]
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [TopologicalSpace.SeparableSpace K₁] [CompactSpace K₁] [Nonempty K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [TopologicalSpace.SeparableSpace K₂] [CompactSpace K₂] [Nonempty K₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {Z : Ω → C(K₁, ℝ) × C(K₂, ℝ)}
    (τ₁ : C(K₁, ℝ)) (τ₂ : C(K₂, ℝ)) {a d : ℝ}
    (hτ₁ : ∀ s, a ≤ τ₁ s) (hτ₂ : ∀ t, τ₂ t ≤ d) (hgap : d - a < 1)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P)
    (hXatom : NullSingletonClass (Measure.map X P))
    [OpensMeasurableSpace (ℝ × (C(K₁, ℝ) × C(K₂, ℝ)))] :
    ∀ᵐ ω ∂P, affineIntervalMinimumDifference τ₁ τ₂ (X ω, Z ω) ≠ 0 := by
  exact ae_indep_strict_section_ne_const hX hZ hXZ hXatom
    (measurable_affineIntervalMinimumDifference τ₁ τ₂)
    (fun z => affineIntervalMinimumDifference_strictMono τ₁ τ₂ hτ₁ hτ₂ hgap z.1 z.2) 0

/-- Brownian bridge minima over two separated intervals with endpoints strictly inside `(0,1)`
almost surely have different values. The gap increment is an independent atomless parameter, and
the difference of minima is strictly increasing in that parameter. -/
theorem ae_brownianBridge_separated_interval_minima_ne {Ω K₁ K₂ : Type*}
    [MeasurableSpace Ω]
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [TopologicalSpace.SeparableSpace K₁] [CompactSpace K₁] [Nonempty K₁]
    [SecondCountableTopology K₁] [LocallyCompactSpace K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [TopologicalSpace.SeparableSpace K₂] [CompactSpace K₂] [Nonempty K₂]
    [SecondCountableTopology K₂] [LocallyCompactSpace K₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {a d : ℝ} {b c : ℝ≥0} (hbcR : (b : ℝ) < c) (hcd : (c : ℝ) ≤ d)
    (ha : 0 < a) (hd : d < 1)
    (v₁ : K₁ → ℝ≥0) (v₂ : K₂ → ℝ≥0)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (hv₁a : ∀ s, a ≤ (v₁ s : ℝ)) (hv₁b : ∀ s, (v₁ s : ℝ) ≤ b)
    (hv₂c : ∀ t, c ≤ (v₂ t : ℝ)) (hv₂d : ∀ t, (v₂ t : ℝ) ≤ d)
    [OpensMeasurableSpace (ℝ × (C(K₁, ℝ) × C(K₂, ℝ)))] :
    ∀ᵐ ω ∂P,
      affineIntervalMinimumDifference
        ⟨fun s => (v₁ s : ℝ), NNReal.continuous_coe.comp hv₁⟩
        ⟨fun t => (v₂ t : ℝ), NNReal.continuous_coe.comp hv₂⟩
        (W c ω - W b ω,
          brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω) ≠ 0 := by
  have hbc : b < c := by exact_mod_cast hbcR
  have hc1R : (c : ℝ) ≤ 1 := hcd.trans (le_of_lt hd)
  have hc1 : c ≤ (1 : ℝ≥0) := by exact_mod_cast hc1R
  have hvar : nnDist (c : ℝ) (b : ℝ) ≠ 0 := by
    intro hz
    have hzR : (nnDist (c : ℝ) (b : ℝ) : ℝ) = 0 := by exact_mod_cast hz
    have hdist : dist (c : ℝ) (b : ℝ) = 0 := by simpa only [dist_nnDist] using hzR
    have hcb : (c : ℝ) = b := dist_eq_zero.mp hdist
    exact (ne_of_gt hbcR) hcb
  have hatom : NullSingletonClass (Measure.map (fun ω => W c ω - W b ω) P) := by
    have hlaw := hW.hasLaw_sub c b
    change NullSingletonClass (Measure.map (W c - W b) P)
    rw [hlaw.map_eq]
    exact nullSingletonClass_gaussianReal hvar
  obtain ⟨Z, rfl, hXZ⟩ := brownian_gap_residual_interval_paths_indep
    hW hcont hbc hc1 v₁ v₂ hv₁ hv₂ hv₁b hv₂c
  have hZ : AEMeasurable
      (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂) P :=
    aemeasurable_brownian_gap_residual_interval_paths hW hcont v₁ v₂ hv₁ hv₂
  let τ₁ : C(K₁, ℝ) := ⟨fun s => (v₁ s : ℝ), NNReal.continuous_coe.comp hv₁⟩
  let τ₂ : C(K₂, ℝ) := ⟨fun t => (v₂ t : ℝ), NNReal.continuous_coe.comp hv₂⟩
  have hτ₁ : ∀ s, a ≤ τ₁ s := fun s => hv₁a s
  have hτ₂ : ∀ t, τ₂ t ≤ d := fun t => hv₂d t
  have hgap : d - a < 1 := by linarith
  have hX : AEMeasurable (fun ω => W c ω - W b ω) P :=
    (hW.aemeasurable c).sub (hW.aemeasurable b)
  simpa [τ₁, τ₂] using
    (ae_affineIntervalMinimumDifference_ne_zero τ₁ τ₂ hτ₁ hτ₂ hgap hX hZ hXZ hatom)

/-- The minimum of a Brownian bridge on a compact interval parametrized by `v`. -/
noncomputable def brownianBridgeIntervalMinimum {Ω K : Type*}
    {W : ℝ≥0 → Ω → ℝ} (ω : Ω) (v : K → ℝ≥0) : ℝ :=
  sInf (Set.range fun s => W (v s) ω - (v s : ℝ) * W 1 ω)

/-- The Brownian bridge has different minimum values on any two separated compact intervals
strictly inside `(0,1)`, almost surely. -/
theorem ae_brownianBridge_separated_interval_values_ne {Ω K₁ K₂ : Type*}
    [MeasurableSpace Ω]
    [TopologicalSpace K₁] [MeasurableSpace K₁] [BorelSpace K₁]
    [TopologicalSpace.SeparableSpace K₁] [CompactSpace K₁] [Nonempty K₁]
    [SecondCountableTopology K₁] [LocallyCompactSpace K₁]
    [TopologicalSpace K₂] [MeasurableSpace K₂] [BorelSpace K₂]
    [TopologicalSpace.SeparableSpace K₂] [CompactSpace K₂] [Nonempty K₂]
    [SecondCountableTopology K₂] [LocallyCompactSpace K₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {a d : ℝ} {b c : ℝ≥0} (hbcR : (b : ℝ) < c) (hcd : (c : ℝ) ≤ d)
    (ha : 0 < a) (hd : d < 1)
    (v₁ : K₁ → ℝ≥0) (v₂ : K₂ → ℝ≥0)
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (hv₁a : ∀ s, a ≤ (v₁ s : ℝ)) (hv₁b : ∀ s, (v₁ s : ℝ) ≤ b)
    (hv₂c : ∀ t, c ≤ (v₂ t : ℝ)) (hv₂d : ∀ t, (v₂ t : ℝ) ≤ d)
    [OpensMeasurableSpace (ℝ × (C(K₁, ℝ) × C(K₂, ℝ)))] :
    ∀ᵐ ω ∂P,
      brownianBridgeIntervalMinimum (W := W) ω v₁ ≠
        brownianBridgeIntervalMinimum (W := W) ω v₂ := by
  have hdiff := ae_brownianBridge_separated_interval_minima_ne hW hcont hbcR hcd ha hd
    v₁ v₂ hv₁ hv₂ hv₁a hv₁b hv₂c hv₂d
  let τ₁ : C(K₁, ℝ) := ⟨fun s => (v₁ s : ℝ), NNReal.continuous_coe.comp hv₁⟩
  let τ₂ : C(K₂, ℝ) := ⟨fun t => (v₂ t : ℝ), NNReal.continuous_coe.comp hv₂⟩
  filter_upwards [hdiff] with ω hdiffω
  intro heq
  apply hdiffω
  have hEarly : (fun s => W (v₁ s) ω - (v₁ s : ℝ) * W 1 ω) =
      (fun s => (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1 s -
        (W c ω - W b ω) * τ₁ s) := by
    funext s
    simp [brownianGapResidualIntervalPaths, τ₁]
    ring
  have hLate : (fun t => W (v₂ t) ω - (v₂ t : ℝ) * W 1 ω) =
      (fun t => (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2 t +
        (W c ω - W b ω) * (1 - τ₂ t)) := by
    funext t
    simp [brownianGapResidualIntervalPaths, τ₂]
    ring
  have hminEarly : brownianBridgeIntervalMinimum (W := W) ω v₁ =
      sInf (Set.range fun s =>
        (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1 s -
          (W c ω - W b ω) * τ₁ s) := by
    exact congrArg (fun f : K₁ → ℝ => sInf (Set.range f)) hEarly
  have hminLate : brownianBridgeIntervalMinimum (W := W) ω v₂ =
      sInf (Set.range fun t =>
        (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2 t +
          (W c ω - W b ω) * (1 - τ₂ t)) := by
    exact congrArg (fun f : K₂ → ℝ => sInf (Set.range f)) hLate
  have hminEarly' :
      sInf (Set.range (⇑(brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1 -
        Function.const K₁ (W c ω - W b ω) * ⇑τ₁)) =
      brownianBridgeIntervalMinimum (W := W) ω v₁ := by
    have hfun : (⇑(brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1 -
        Function.const K₁ (W c ω - W b ω) * ⇑τ₁) =
        (fun s => (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).1 s -
          (W c ω - W b ω) * τ₁ s) := by
      funext s
      simp
    rw [hfun]
    exact hminEarly.symm
  have hminLate' :
      sInf (Set.range (⇑(brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2 +
        Function.const K₂ (W c ω - W b ω) *
          (⇑(1 : C(K₂, ℝ)) - ⇑τ₂))) =
      brownianBridgeIntervalMinimum (W := W) ω v₂ := by
    have hfun : (⇑(brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2 +
        Function.const K₂ (W c ω - W b ω) *
          (⇑(1 : C(K₂, ℝ)) - ⇑τ₂)) =
        (fun t => (brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω).2 t +
          (W c ω - W b ω) * (1 - τ₂ t)) := by
      funext t
      simp
    rw [hfun]
    exact hminLate.symm
  have hbridge : affineIntervalMinimumDifference τ₁ τ₂
      (W c ω - W b ω,
        brownianGapResidualIntervalPaths hcont b c v₁ v₂ hv₁ hv₂ ω) =
      brownianBridgeIntervalMinimum (W := W) ω v₂ -
        brownianBridgeIntervalMinimum (W := W) ω v₁ := by
    simp only [affineIntervalMinimumDifference, FunLike.coe_add, FunLike.coe_sub,
      FunLike.coe_mul, ContinuousMap.coe_const]
    rw [hminLate', hminEarly']
  rw [hbridge, heq]
  simp

/-- Embed a nonnegative rational endpoint in `ℝ≥0`. -/
def rationalEndpointNNReal (q : ℚ) (hq : 0 ≤ q) : ℝ≥0 :=
  ⟨(q : ℝ), by exact_mod_cast hq⟩

/-- Brownian bridge minimum on the rational interval `[p,q]`, packaged using a subtype interval. -/
noncomputable def brownianBridgeRationalIntervalMinimum {Ω : Type*}
    {W : ℝ≥0 → Ω → ℝ} (ω : Ω) (p q : ℚ) (hp : 0 ≤ p) (hpq : p ≤ q) : ℝ :=
  brownianBridgeIntervalMinimum (W := W) ω
    (fun s : Set.Icc (rationalEndpointNNReal p hp)
      (rationalEndpointNNReal q (le_trans hp hpq)) => s.1)

set_option linter.style.haveILetI false in
/-- A single full-measure event gives distinct Brownian bridge minima on every pair of disjoint
rational closed intervals contained in `(0,1)`. This is the countable reduction used to rule out
equal-valued local minima. -/
theorem ae_brownianBridge_all_rational_interval_minima_distinct {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ a b c d : ℚ,
      (ha : 0 < a) → (hab : a ≤ b) → (hbc : b < c) → (hcd : c ≤ d) → (hd : d < 1) →
      brownianBridgeRationalIntervalMinimum (W := W) ω a b (le_of_lt ha) hab ≠
        brownianBridgeRationalIntervalMinimum (W := W) ω c d
          (by linarith [ha, hab, hbc]) hcd := by
  apply ae_all_iff.2
  intro a
  apply ae_all_iff.2
  intro b
  apply ae_all_iff.2
  intro c
  apply ae_all_iff.2
  intro d
  by_cases hcond : 0 < a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧ d < 1
  · rcases hcond with ⟨ha, hab, hbc, hcd, hd⟩
    have hA : 0 ≤ a := le_of_lt ha
    have hB : 0 ≤ b := le_trans hA hab
    have hC : 0 ≤ c := le_trans hB (le_of_lt hbc)
    have hD : 0 ≤ d := le_trans hC hcd
    let A : ℝ≥0 := rationalEndpointNNReal a hA
    let B : ℝ≥0 := rationalEndpointNNReal b hB
    let C : ℝ≥0 := rationalEndpointNNReal c hC
    let D : ℝ≥0 := rationalEndpointNNReal d hD
    let K₁ := Set.Icc A B
    let K₂ := Set.Icc C D
    let v₁ : K₁ → ℝ≥0 := fun s => s.1
    let v₂ : K₂ → ℝ≥0 := fun t => t.1
    have hAB : A ≤ B := by
      change (a : ℝ) ≤ b
      exact_mod_cast hab
    have hBC : B < C := by
      change (b : ℝ) < c
      exact_mod_cast hbc
    have hCD : C ≤ D := by
      change (c : ℝ) ≤ d
      exact_mod_cast hcd
    letI : Nonempty K₁ := ⟨⟨A, ⟨le_rfl, hAB⟩⟩⟩
    letI : Nonempty K₂ := ⟨⟨C, ⟨le_rfl, hCD⟩⟩⟩
    have hv₁ : Continuous v₁ := continuous_subtypeVal
    have hv₂ : Continuous v₂ := continuous_subtypeVal
    have hv₁a : ∀ s, (a : ℝ) ≤ (v₁ s : ℝ) := by
      intro s
      exact_mod_cast s.2.1
    have hv₁b : ∀ s, (v₁ s : ℝ) ≤ b := by
      intro s
      exact_mod_cast s.2.2
    have hv₂c : ∀ t, (c : ℝ) ≤ (v₂ t : ℝ) := by
      intro t
      exact_mod_cast t.2.1
    have hv₂d : ∀ t, (v₂ t : ℝ) ≤ d := by
      intro t
      exact_mod_cast t.2.2
    have hfixed := ae_brownianBridge_separated_interval_values_ne hW hcont
      (a := (a : ℝ)) (d := (d : ℝ)) (b := B) (c := C)
      hBC hCD (by exact_mod_cast ha) (by exact_mod_cast hd)
      v₁ v₂ hv₁ hv₂ hv₁a hv₁b hv₂c hv₂d
    filter_upwards [hfixed] with ω hω
    intro ha' hab' hbc' hcd' hd'
    simpa [brownianBridgeRationalIntervalMinimum, rationalEndpointNNReal,
      A, B, C, D, K₁, K₂, v₁, v₂] using hω
  · apply Filter.Eventually.of_forall
    intro ω ha hab hbc hcd hd
    exact False.elim (hcond ⟨ha, hab, hbc, hcd, hd⟩)
end LISPowerLaw.Proofs.Regularity

end
