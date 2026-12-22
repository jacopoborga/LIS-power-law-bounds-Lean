module

public import LISPowerLaw.Proofs.Lemma25.FirstPassageTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25
/-- At time `t`, the tilted probability of still being in `[0,1]` is bounded
by the exponential tail which integrates to the potential estimate. -/
theorem finite_tilt_level_one_le_exp_decay
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (t : ℝ≥0) :
    finiteTiltMeasure P η a aStar t {ω | η t ω ≤ 1} ≤
      ENNReal.ofReal (Real.exp (aStar - (t : ℝ) * a)) := by
  simpa using finite_tilt_state_le_level P η ν hη haStar t 1

/-- Real-valued form of the preceding small-state probability estimate. -/
theorem finite_tilt_level_one_toReal_le_exp_decay
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (t : ℝ≥0) :
    (finiteTiltMeasure P η a aStar t {ω | η t ω ≤ 1}).toReal ≤
      Real.exp (aStar - (t : ℝ) * a) := by
  have hprob := finite_tilt_level_one_le_exp_decay (a := a) P η ν hη haStar t
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hprob)

/-- For a process with nondecreasing paths almost everywhere, the measure of
the event that the state is below a fixed level decreases with time. -/
theorem state_sublevel_measure_antitone
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t : ℝ≥0 => η t ω)) :
    Antitone (fun t : ℝ≥0 => μ {ω | η t ω ≤ x}) := by
  intro s t hst
  apply measure_mono_ae
  filter_upwards [hmono] with ω hω hωt
  exact le_trans (hω hst) hωt

/-- The finite-horizon tilted measure preserves the decreasing-in-time
property of state sublevel probabilities. -/
theorem finite_tilt_sublevel_measure_antitone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (a aStar : ℝ) (n : ℝ≥0) (x : ℝ) :
    Antitone (fun t : ℝ≥0 =>
      finiteTiltMeasure P η a aStar n {ω | η t ω ≤ x}) := by
  have hmonoP : ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => η t ω) := by
    filter_upwards [hη.2.1] with ω hω
    exact hω.2.1
  have habs : finiteTiltMeasure P η a aStar n ≪ P := by
    change (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (aStar * η n ω - (n : ℝ) * a)))) ≪ P
    exact MeasureTheory.withDensity_absolutelyContinuous P _
  have hmonoQ : ∀ᵐ ω ∂(finiteTiltMeasure P η a aStar n),
      Monotone (fun t : ℝ≥0 => η t ω) := by
    rw [ae_iff]
    exact habs (ae_iff.mp hmonoP)
  exact state_sublevel_measure_antitone _ _ _ hmonoQ

/-- The tilted law at horizon `n` has the same one-time state marginal at
every earlier time `t`; hence its lower-tail estimate is uniform in horizon. -/
theorem finite_tilt_horizon_state_le_level
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t n : ℝ≥0) (htn : t ≤ n) (x : ℝ) :
    finiteTiltMeasure P η a aStar n {ω | η t ω ≤ x} ≤
      ENNReal.ofReal (Real.exp (aStar * x - (t : ℝ) * a)) := by
  let Qn : Measure Ω := finiteTiltMeasure P η a aStar n
  let Qt : Measure Ω := finiteTiltMeasure P η a aStar t
  have hQnProb : IsProbabilityMeasure Qn := by
    dsimp [Qn, finiteTiltMeasure]
    exact finite_tilt_measure_isProbabilityMeasure P η ν hη haStar hext hval n
  have hQtProb : IsProbabilityMeasure Qt := by
    dsimp [Qt, finiteTiltMeasure]
    exact finite_tilt_measure_isProbabilityMeasure P η ν hη haStar hext hval t
  have hQnFin : IsFiniteMeasure Qn :=
    ⟨by rw [hQnProb.measure_univ]; exact ENNReal.one_lt_top⟩
  have hQtFin : IsFiniteMeasure Qt :=
    ⟨by rw [hQtProb.measure_univ]; exact ENNReal.one_lt_top⟩
  have hηtP := subordinator_time_aemeasurable P η ν hη t
  have hQnac : Qn ≪ P := by
    change (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (aStar * η n ω - (n : ℝ) * a)))) ≪ P
    exact MeasureTheory.withDensity_absolutelyContinuous P _
  have hQtac : Qt ≪ P := by
    change (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (aStar * η t ω - (t : ℝ) * a)))) ≪ P
    exact MeasureTheory.withDensity_absolutelyContinuous P _
  have hηtQn : AEMeasurable (η t) Qn := hηtP.mono_ac hQnac
  have hηtQt : AEMeasurable (η t) Qt := hηtP.mono_ac hQtac
  have hmap : Qn.map (η t) = Qt.map (η t) := by
    have hQnMapFin : IsFiniteMeasure (Qn.map (η t)) :=
      @Measure.isFiniteMeasure_map Ω ℝ _ _ Qn hQnFin (η t)
    have hQtMapFin : IsFiniteMeasure (Qt.map (η t)) :=
      @Measure.isFiniteMeasure_map Ω ℝ _ _ Qt hQtFin (η t)
    apply @MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure ℝ
      _ _ _ _ _ _ hQnMapFin hQtMapFin
    intro f
    have hf : Measurable (fun y : ℝ => f y) := f.continuous.measurable
    calc
      ∫ y, f y ∂(Qn.map (η t)) = ∫ ω, f (η t ω) ∂Qn := by
        exact integral_map hηtQn f.continuous.aestronglyMeasurable
      _ = ∫ ω, f (η t ω) ∂Qt := by
        simpa [Qn, Qt, finiteTiltMeasure] using
          (finite_tilt_marginal_consistent P η ν hη haStar hext hval
            t n htn (fun y => f y) hf)
      _ = ∫ y, f y ∂(Qt.map (η t)) := by
        symm
        exact integral_map hηtQt f.continuous.aestronglyMeasurable
  have hmapQn := Measure.map_apply₀ hηtQn
    (measurableSet_Iic.nullMeasurableSet : NullMeasurableSet (Set.Iic x) (Qn.map (η t)))
  have hmapQt := Measure.map_apply₀ hηtQt
    (measurableSet_Iic.nullMeasurableSet : NullMeasurableSet (Set.Iic x) (Qt.map (η t)))
  have hstate : Qn {ω | η t ω ≤ x} = Qt {ω | η t ω ≤ x} := by
    calc
      _ = (Qn.map (η t)) (Set.Iic x) := by rw [hmapQn]; rfl
      _ = (Qt.map (η t)) (Set.Iic x) := by rw [hmap]
      _ = _ := by rw [hmapQt]; rfl
  rw [hstate]
  simpa [Qt] using finite_tilt_state_le_level P η ν hη haStar t x

/-- Real-valued form of the horizon-uniform tilted lower-tail estimate. -/
theorem finite_tilt_horizon_state_toReal_le_exp_decay
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t n : ℝ≥0) (htn : t ≤ n) (x : ℝ) :
    (finiteTiltMeasure P η a aStar n {ω | η t ω ≤ x}).toReal ≤
      Real.exp (aStar * x - (t : ℝ) * a) := by
  have hprob := finite_tilt_horizon_state_le_level
    P η ν hη haStar hext hval t n htn x
  simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob)

/-- The one-time state marginal under a later tilt agrees exactly with the
tilt made at the observation time. -/
theorem finite_tilt_horizon_state_measure_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t n : ℝ≥0) (htn : t ≤ n) (x : ℝ) :
    finiteTiltMeasure P η a aStar n {ω | η t ω ≤ x} =
      finiteTiltMeasure P η a aStar t {ω | η t ω ≤ x} := by
  let Qn : Measure Ω := finiteTiltMeasure P η a aStar n
  let Qt : Measure Ω := finiteTiltMeasure P η a aStar t
  have hQnProb : IsProbabilityMeasure Qn := by
    dsimp [Qn, finiteTiltMeasure]
    exact finite_tilt_measure_isProbabilityMeasure P η ν hη haStar hext hval n
  have hQtProb : IsProbabilityMeasure Qt := by
    dsimp [Qt, finiteTiltMeasure]
    exact finite_tilt_measure_isProbabilityMeasure P η ν hη haStar hext hval t
  have hQnFin : IsFiniteMeasure Qn :=
    ⟨by rw [hQnProb.measure_univ]; exact ENNReal.one_lt_top⟩
  have hQtFin : IsFiniteMeasure Qt :=
    ⟨by rw [hQtProb.measure_univ]; exact ENNReal.one_lt_top⟩
  have hηtP := subordinator_time_aemeasurable P η ν hη t
  have hQnac : Qn ≪ P := by
    change (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (aStar * η n ω - (n : ℝ) * a)))) ≪ P
    exact MeasureTheory.withDensity_absolutelyContinuous P _
  have hQtac : Qt ≪ P := by
    change (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (aStar * η t ω - (t : ℝ) * a)))) ≪ P
    exact MeasureTheory.withDensity_absolutelyContinuous P _
  have hηtQn : AEMeasurable (η t) Qn := hηtP.mono_ac hQnac
  have hηtQt : AEMeasurable (η t) Qt := hηtP.mono_ac hQtac
  have hmap : Qn.map (η t) = Qt.map (η t) := by
    have hQnMapFin : IsFiniteMeasure (Qn.map (η t)) :=
      @Measure.isFiniteMeasure_map Ω ℝ _ _ Qn hQnFin (η t)
    have hQtMapFin : IsFiniteMeasure (Qt.map (η t)) :=
      @Measure.isFiniteMeasure_map Ω ℝ _ _ Qt hQtFin (η t)
    apply @MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure ℝ
      _ _ _ _ _ _ hQnMapFin hQtMapFin
    intro f
    have hf : Measurable (fun y : ℝ => f y) := f.continuous.measurable
    calc
      ∫ y, f y ∂(Qn.map (η t)) = ∫ ω, f (η t ω) ∂Qn := by
        exact integral_map hηtQn f.continuous.aestronglyMeasurable
      _ = ∫ ω, f (η t ω) ∂Qt := by
        simpa [Qn, Qt, finiteTiltMeasure] using
          (finite_tilt_marginal_consistent P η ν hη haStar hext hval
            t n htn (fun y => f y) hf)
      _ = ∫ y, f y ∂(Qt.map (η t)) := by
        symm
        exact integral_map hηtQt f.continuous.aestronglyMeasurable
  have hmapQn := Measure.map_apply₀ hηtQn
    (measurableSet_Iic.nullMeasurableSet : NullMeasurableSet (Set.Iic x) (Qn.map (η t)))
  have hmapQt := Measure.map_apply₀ hηtQt
    (measurableSet_Iic.nullMeasurableSet : NullMeasurableSet (Set.Iic x) (Qt.map (η t)))
  have hstate : Qn {ω | η t ω ≤ x} = Qt {ω | η t ω ≤ x} := by
    calc
      _ = (Qn.map (η t)) (Set.Iic x) := by rw [hmapQn]; rfl
      _ = (Qt.map (η t)) (Set.Iic x) := by rw [hmap]
      _ = _ := by rw [hmapQt]; rfl
  exact hstate

/-- Under consistent finite-horizon tilts, the probability that the state at
its own time is below a fixed level is antitone in time. -/
theorem finite_tilt_diagonal_sublevel_antitone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (x : ℝ) :
    Antitone (fun t : ℝ≥0 =>
      finiteTiltMeasure P η a aStar t {ω | η t ω ≤ x}) := by
  intro s t hst
  have hstate := finite_tilt_horizon_state_measure_eq
    P η ν hη haStar hext hval s t hst x
  have hpath := finite_tilt_sublevel_measure_antitone P η ν hη a aStar t x hst
  change finiteTiltMeasure P η a aStar t {ω | η t ω ≤ x} ≤
    finiteTiltMeasure P η a aStar s {ω | η s ω ≤ x}
  calc
    _ ≤ finiteTiltMeasure P η a aStar t {ω | η s ω ≤ x} := hpath
    _ = _ := hstate

/-- Taking real probabilities preserves the decreasing property of the
diagonal tilted sublevel function. -/
theorem finite_tilt_diagonal_sublevel_toReal_antitone
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (x : ℝ) :
    Antitone (fun t : ℝ≥0 =>
      (finiteTiltMeasure P η a aStar t {ω | η t ω ≤ x}).toReal) := by
  intro s t hst
  have hle := finite_tilt_diagonal_sublevel_antitone
    P η ν hη haStar hext hval x hst
  have hprob := finite_tilt_measure_isProbabilityMeasure
    P η ν hη haStar hext hval s
  have hfinite : finiteTiltMeasure P η a aStar s {ω | η s ω ≤ x} < ∞ := by
    calc
      _ ≤ finiteTiltMeasure P η a aStar s Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := hprob.measure_univ
      _ < ∞ := ENNReal.one_lt_top
  exact ENNReal.toReal_mono hfinite.ne hle

/-- The infinite-horizon potential of the unit interval, written as the
integral of the diagonal tilted state probabilities, is finite. -/
theorem finite_tilt_initial_unit_potential_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) {a aStar : ℝ} (ha : 0 < a)
    (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a) :
    ∫ t in Set.Ioi (0 : ℝ),
      (finiteTiltMeasure P η a aStar (Real.toNNReal t)
        {ω | η (Real.toNNReal t) ω ≤ 1}).toReal ∂volume ≤ Real.exp aStar / a := by
  let f : ℝ → ℝ := fun t =>
    (finiteTiltMeasure P η a aStar (Real.toNNReal t)
      {ω | η (Real.toNNReal t) ω ≤ 1}).toReal
  let g : ℝ → ℝ := fun t => Real.exp (aStar - a * t)
  have hfanti : Antitone f := by
    intro s t hst
    dsimp [f]
    exact finite_tilt_diagonal_sublevel_toReal_antitone
      P η ν hη haStar hext hval 1 (Real.toNNReal_mono hst)
  have hfm : Measurable f := hfanti.measurable
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have hbase : IntegrableOn (fun t : ℝ => Real.exp ((-a) * t))
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hEq : g = fun t : ℝ => Real.exp aStar * Real.exp ((-a) * t) := by
      funext t
      dsimp [g]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hEq]
    exact hbase.const_mul (Real.exp aStar)
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ), f t ≤ g t := by
    intro t ht
    have hstate := finite_tilt_level_one_toReal_le_exp_decay
      (a := a) P η ν hη haStar (Real.toNNReal t)
    have hcoe : ((Real.toNNReal t : ℝ≥0) : ℝ) = t :=
      Real.coe_toNNReal t (le_of_lt ht)
    simpa [f, g, hcoe, mul_comm] using hstate
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    apply hg_int.mono' (hfm.aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hf0 : 0 ≤ f t := ENNReal.toReal_nonneg
    have hg0 : 0 ≤ g t := Real.exp_nonneg _
    simpa [Real.norm_eq_abs, abs_of_nonneg hf0, abs_of_nonneg hg0] using hpoint t ht
  have hcompare := setIntegral_mono_on hf_int hg_int measurableSet_Ioi hpoint
  have hbaseval :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-a) * t) ∂volume = 1 / a := by
    rw [integral_exp_mul_Ioi (by linarith : -a < 0) 0]
    simp
  have hgval : ∫ t in Set.Ioi (0 : ℝ), g t ∂volume = Real.exp aStar / a := by
    calc
      _ = Real.exp aStar *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-a) * t) ∂volume := by
        rw [show g = fun t : ℝ => Real.exp aStar * Real.exp ((-a) * t) by
          funext t
          dsimp [g]
          rw [← Real.exp_add]
          congr 1
          ring]
        rw [integral_const_mul]
      _ = _ := by rw [hbaseval]; field_simp [ha.ne']
  exact hcompare.trans_eq hgval

/-- Any two disjoint finite groups of ordered subordinator increments are
independent; this is the finite-grid independence used at dyadic entrances. -/
theorem disjoint_subordinator_increment_groups_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (N : ℕ)
    (s t : Fin N → ℝ≥0) (hle : ∀ i, s i ≤ t i)
    (hdisj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i)
    (A B : Finset (Fin N)) (hAB : Disjoint A B) :
    IndepFun
      (fun ω (i : A) => η (t i.1) ω - η (s i.1) ω)
      (fun ω (i : B) => η (t i.1) ω - η (s i.1) ω) P := by
  have hI := hη.2.2.2.1 N s t hle hdisj
  have hmeas : ∀ i : Fin N,
      AEMeasurable (fun ω => η (t i) ω - η (s i) ω) P := by
    intro i
    exact (subordinator_time_aemeasurable P η ν hη (t i)).sub
      (subordinator_time_aemeasurable P η ν hη (s i))
  exact hI.indepFun_finset₀ A B hAB hmeas

/-- A finite ordered vector of subordinator states is independent of the next
increment. The proof decomposes the states into their consecutive increments. -/
theorem finite_grid_state_vector_indep_future
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (j : ℕ)
    (times : ℕ → ℝ≥0) (htimes : Monotone times) (δ : ℝ≥0) :
    IndepFun
      (fun ω (i : Fin (j + 1)) => η (times i.val) ω)
      (fun ω => η (times j + δ) ω - η (times j) ω) P := by
  let starts : Fin (j + 2) → ℝ≥0 := fun k =>
    if k.val = 0 then 0 else times (k.val - 1)
  let ends : Fin (j + 2) → ℝ≥0 := fun k =>
    if k.val ≤ j then times k.val else times j + δ
  let Δ : Fin (j + 2) → Ω → ℝ := fun k ω => η (ends k) ω - η (starts k) ω
  let A : Finset (Fin (j + 2)) := Finset.univ.erase (Fin.last (j + 1))
  let B : Finset (Fin (j + 2)) := {Fin.last (j + 1)}
  have hle : ∀ k, starts k ≤ ends k := by
    intro k
    by_cases hk0 : k.val = 0
    · have hkeq : k = 0 := Fin.ext hk0
      simp [starts, ends, hkeq]
    · by_cases hkj : k.val ≤ j
      · have hkne : k ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        simpa [starts, ends, hkne, hkj] using htimes (Nat.sub_le k.val 1)
      · have hkval : k.val = j + 1 := by omega
        have hkne : k ≠ 0 := fun h => by rw [h] at hkval; simp at hkval
        simp [starts, ends, hkne, hkval]
  have hdisj : ∀ k l, k ≠ l → ends k ≤ starts l ∨ ends l ≤ starts k := by
    intro k l hkl
    by_cases hklval : k.val < l.val
    · have hkbound : k.val ≤ j := by omega
      have htimesle : k.val ≤ l.val - 1 := by omega
      have hlne : l.val ≠ 0 := by omega
      left
      calc
        ends k = times k.val := by simp [ends, hkbound]
        _ ≤ times (l.val - 1) := htimes htimesle
        _ = starts l := by
          change times (l.val - 1) = (if l.val = 0 then 0 else times (l.val - 1))
          simp [hlne]
    · have hlkval : l.val < k.val := by omega
      have hlbound : l.val ≤ j := by omega
      have htimesle : l.val ≤ k.val - 1 := by omega
      have hkne : k.val ≠ 0 := by omega
      right
      calc
        ends l = times l.val := by simp [ends, hlbound]
        _ ≤ times (k.val - 1) := htimes htimesle
        _ = starts k := by
          change times (k.val - 1) = (if k.val = 0 then 0 else times (k.val - 1))
          simp [hkne]
  have hAB : Disjoint A B := by
    simp [A, B]
  have hInc := disjoint_subordinator_increment_groups_indep
    P η ν hη (j + 2) starts ends hle hdisj A B hAB
  let pastIndex : ℕ → A := fun k =>
    let q : Fin (j + 2) := ⟨Nat.min k j,
      Nat.lt_of_le_of_lt (Nat.min_le_right k j) (by omega)⟩
    ⟨q, by
      change q ∈ Finset.univ.erase (Fin.last (j + 1))
      apply Finset.mem_erase.mpr
      constructor
      · intro h
        have hmin : Nat.min k j ≤ j := Nat.min_le_right k j
        have hv : Nat.min k j = j + 1 := by
          have hv := congrArg Fin.val h
          simpa [q] using hv
        omega
      · simp⟩
  let pastMap : (↑A → ℝ) → (Fin (j + 1) → ℝ) := fun d i =>
    ∑ k ∈ Finset.range (i.val + 1),
      d (pastIndex k)
  let futureMap : (↑B → ℝ) → ℝ := fun d => d ⟨Fin.last (j + 1), by simp [B]⟩
  have hpastMap : Measurable pastMap := by
    apply measurable_pi_iff.2
    intro i
    dsimp [pastMap]
    fun_prop
  have hfutureMap : Measurable futureMap := by
    dsimp [futureMap]
    fun_prop
  have hcomp := hInc.comp hpastMap hfutureMap
  let past : Ω → Fin (j + 1) → ℝ := fun ω i => η (times i.val) ω
  let future : Ω → ℝ := fun ω => η (times j + δ) ω - η (times j) ω
  have hpastEq : (fun ω => pastMap (fun i : A => Δ i.1 ω)) =ᵐ[P] past := by
    filter_upwards [hη.2.1] with ω hω
    rcases hω with ⟨hzero, hmono, _⟩
    funext i
    let F : ℕ → ℝ := fun n => if n = 0 then η 0 ω else η (times (n - 1)) ω
    have hFmono : Monotone F := by
      intro m n hmn
      by_cases hm : m = 0
      · subst m
        by_cases hn : n = 0
        · simp [F, hn]
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
          have hzero_le : η 0 ω ≤ η (times (n - 1)) ω := hmono (bot_le)
          simpa [F, hn] using hzero_le
      · by_cases hn : n = 0
        · omega
        · have htime : times (m - 1) ≤ times (n - 1) :=
            htimes (Nat.sub_le_sub_right hmn 1)
          simpa [F, hm, hn] using hmono htime
    have htel := Finset.sum_range_tsub hFmono (i.val + 1)
    have hterm : ∀ k ∈ Finset.range (i.val + 1),
        Δ (pastIndex k).1 ω = F (k + 1) - F k := by
      intro k hk
      have hkval : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hjbound : i.val ≤ j := by omega
      have hkmin : Nat.min k j = k := Nat.min_eq_left (by omega)
      have hk_le_j : k ≤ j := by omega
      by_cases hk0 : k = 0
      · subst k
        simp [Δ, starts, ends, pastIndex, F, hzero]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        simp [Δ, starts, ends, pastIndex, F, hk0, hk_le_j]
    simp only [pastMap]
    rw [Finset.sum_congr rfl hterm, htel]
    simp [F, hzero, past]
  have hfutureEq : (fun ω => futureMap (fun i : B => Δ i.1 ω)) =ᵐ[P] future := by
    filter_upwards with ω
    simp [futureMap, future, Δ, starts, ends, B]
  have hleft : (fun ω => pastMap (fun i : A => Δ i.1 ω)) =ᵐ[P]
      fun ω i => η (times i.val) ω := hpastEq
  have hright : (fun ω => futureMap (fun i : B => Δ i.1 ω)) =ᵐ[P]
      fun ω => η (times j + δ) ω - η (times j) ω := hfutureEq
  have hcomp' := hcomp.congr hleft hright
  simpa [past, future] using hcomp'

/-- The event that a specified grid index is the first strict crossing is
null-measurable, since it is a finite intersection of state sublevel events. -/
theorem finite_grid_firstEntrance_event_nullMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (times : ℕ → ℝ≥0)
    (j : ℕ) (r : ℝ) :
    NullMeasurableSet
      {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
        r ≤ η (times j) ω} P := by
  have hbefore : NullMeasurableSet
      (⋂ i ∈ Finset.range j, {ω | η (times i) ω < r}) P := by
    apply Finset.nullMeasurableSet_biInter
    intro i hi
    exact (subordinator_time_aemeasurable P η ν hη (times i)).nullMeasurableSet_preimage
      measurableSet_Iio
  have hcross : NullMeasurableSet {ω | r ≤ η (times j) ω} P := by
    exact (subordinator_time_aemeasurable P η ν hη (times j)).nullMeasurableSet_preimage
      measurableSet_Ici
  have hEq : {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
      r ≤ η (times j) ω} =
      (⋂ i ∈ Finset.range j, {ω | η (times i) ω < r}) ∩
        {ω | r ≤ η (times j) ω} := by
    ext ω
    simp
  rw [hEq]
  exact hbefore.inter hcross
/-- The first-crossing event factors from any measurable event of the next
increment, as required in the discrete occupation estimate. -/
theorem finite_grid_firstEntrance_future_event_factor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (times : ℕ → ℝ≥0)
    (htimes : Monotone times) (j : ℕ) (δ : ℝ≥0) (r : ℝ)
    (D : Set ℝ) (hD : MeasurableSet D) :
    P ({ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
        r ≤ η (times j) ω} ∩
      {ω | η (times j + δ) ω - η (times j) ω ∈ D}) =
      P {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
        r ≤ η (times j) ω} *
      P {ω | η (times j + δ) ω - η (times j) ω ∈ D} := by
  let past : Ω → Fin (j + 1) → ℝ := fun ω i => η (times i.val) ω
  let future : Ω → ℝ := fun ω => η (times j + δ) ω - η (times j) ω
  let C : Set (Fin (j + 1) → ℝ) := {p |
    (∀ i : Fin (j + 1), i.val < j → p i < r) ∧ r ≤ p (Fin.last j)}
  have hstate := finite_grid_state_vector_indep_future P η ν hη j times htimes δ
  have hC : MeasurableSet C := by
    have hbefore : MeasurableSet
        {p : Fin (j + 1) → ℝ | ∀ i : Fin (j + 1), i.val < j → p i < r} := by
      let Sidx : Finset (Fin (j + 1)) := Finset.univ.filter (fun i => i.val < j)
      have hEq : {p : Fin (j + 1) → ℝ |
          ∀ i : Fin (j + 1), i.val < j → p i < r} =
          ⋂ i ∈ Sidx, {p : Fin (j + 1) → ℝ | p i < r} := by
        ext p
        simp [Sidx]
      rw [hEq]
      apply Finset.measurableSet_biInter Sidx
      intro i hi
      exact measurableSet_lt (measurable_pi_apply i) measurable_const
    have hcross : MeasurableSet
        {p : Fin (j + 1) → ℝ | r ≤ p (Fin.last j)} :=
      measurableSet_le measurable_const (measurable_pi_apply (Fin.last j))
    change MeasurableSet
      ({p : Fin (j + 1) → ℝ |
          ∀ i : Fin (j + 1), i.val < j → p i < r} ∩
        {p : Fin (j + 1) → ℝ | r ≤ p (Fin.last j)})
    exact hbefore.inter hcross
  have hA : {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
      r ≤ η (times j) ω} = past ⁻¹' C := by
    ext ω
    change ((∀ i ∈ Finset.range j, η (times i) ω < r) ∧
      r ≤ η (times j) ω) ↔
      ((∀ i : Fin (j + 1), i.val < j → past ω i < r) ∧
        r ≤ past ω (Fin.last j))
    constructor
    · rintro ⟨hbefore, hcross⟩
      constructor
      · intro i hi
        simpa [past] using hbefore i.val (Finset.mem_range.mpr hi)
      · simpa [past] using hcross
    · rintro ⟨hbefore, hcross⟩
      constructor
      · intro i hi
        have hi' : i < j := Finset.mem_range.mp hi
        simpa [past] using hbefore ⟨i, Nat.lt_succ_of_lt hi'⟩ hi'
      · simpa [past] using hcross
  rw [hA]
  simpa only [Set.preimage] using hstate.measure_inter_preimage_eq_mul C D hC hD

/-- A fixed-time future increment event has the same probability as the
corresponding state event, by stationary increments. -/
theorem subordinator_future_increment_event_prob_eq_state_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (s t : ℝ≥0)
    (D : Set ℝ) (hD : MeasurableSet D) :
    P {ω | η (s + t) ω - η s ω ∈ D} = P {ω | η t ω ∈ D} := by
  have hLaw := hη.2.2.1 s t
  have hηt := subordinator_time_aemeasurable P η ν hη t
  calc
    P {ω | η (s + t) ω - η s ω ∈ D} =
        (P.map (η t)) D := by
          simpa using hLaw.measure_eq (p := fun x : ℝ => x ∈ D) hD
    _ = P {ω | η t ω ∈ D} := by
      rw [Measure.map_apply_of_aemeasurable hηt hD]
      rfl

/-- Distinct indices cannot both be the first grid crossing of a fixed level. -/
theorem finite_grid_firstEntrance_events_disjoint
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (times : ℕ → ℝ≥0)
    (j k : ℕ) (hjk : j ≠ k) (r : ℝ) :
    Disjoint
      {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
        r ≤ η (times j) ω}
      {ω | (∀ i ∈ Finset.range k, η (times i) ω < r) ∧
        r ≤ η (times k) ω} := by
  rw [Set.disjoint_left]
  intro ω hj hk
  rcases lt_or_gt_of_ne hjk with hjk' | hkj
  · exact (not_lt_of_ge hj.2) (hk.1 j (Finset.mem_range.mpr hjk'))
  · exact (not_lt_of_ge hk.2) (hj.1 k (Finset.mem_range.mpr hkj))

/-- The probabilities of the first-crossing events over any finite set of
grid indices sum to at most one. -/
theorem finite_grid_firstEntrance_probability_sum_le_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (times : ℕ → ℝ≥0)
    (r : ℝ) (J : Finset ℕ) :
    (∑ j ∈ J, P {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
      r ≤ η (times j) ω}) ≤ 1 := by
  classical
  let A : ℕ → Set Ω := fun j =>
    {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
      r ≤ η (times j) ω}
  have hdisj : Set.Pairwise (↑J) (fun j k => AEDisjoint P (A j) (A k)) := by
    intro j hj k hk hjk
    exact (finite_grid_firstEntrance_events_disjoint η times j k hjk r).aedisjoint
  have hnull : ∀ j ∈ J, NullMeasurableSet (A j) P := by
    intro j hj
    exact finite_grid_firstEntrance_event_nullMeasurable P η ν hη times j r
  have hsum : P (⋃ j ∈ J, A j) = ∑ j ∈ J, P (A j) :=
    measure_biUnion_finset₀ hdisj hnull
  have hunion : P (⋃ j ∈ J, A j) ≤ P Set.univ :=
    measure_mono (Set.subset_univ _)
  calc
    (∑ j ∈ J, P {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
        r ≤ η (times j) ω}) = P (⋃ j ∈ J, A j) := by
          rw [hsum]
    _ ≤ P Set.univ := hunion
    _ = 1 := hη.1.measure_univ

/-- On a finite grid, the event of crossing the level is the disjoint union
of the events specifying the first crossing index. -/
theorem finite_grid_crossing_event_eq_iUnion_firstEntrance
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (times : ℕ → ℝ≥0)
    (m : ℕ) (r : ℝ) :
    {ω | ∃ i ∈ Finset.range m, r ≤ η (times i) ω} =
      ⋃ j ∈ Finset.range m,
        {ω | (∀ i ∈ Finset.range j, η (times i) ω < r) ∧
          r ≤ η (times j) ω} := by
  ext ω
  induction m with
  | zero => simp
  | succ m ih =>
      constructor
      · rintro ⟨i, hi, hcross⟩
        have hi' : i < m + 1 := by simpa using hi
        by_cases him : i = m
        · subst i
          by_cases hprior : ∃ i ∈ Finset.range m, r ≤ η (times i) ω
          · have hfirst := ih.mp hprior
            rcases Set.mem_iUnion.mp hfirst with ⟨j, hj⟩
            rcases Set.mem_iUnion.mp hj with ⟨hjmem, hA⟩
            exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨
              Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hjmem)), hA⟩⟩
          · have hbefore : ∀ i ∈ Finset.range m, η (times i) ω < r := by
              intro i hi
              by_contra hnot
              exact hprior ⟨i, hi, le_of_not_gt hnot⟩
            exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨by simp,
              And.intro hbefore hcross⟩⟩
        · have hlt : i < m := by omega
          have hfirst := ih.mp ⟨i, by simpa using hlt, hcross⟩
          rcases Set.mem_iUnion.mp hfirst with ⟨j, hj⟩
          rcases Set.mem_iUnion.mp hj with ⟨hjmem, hA⟩
          exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by
            exact Finset.mem_range.mpr
              (Nat.lt_succ_of_lt (Finset.mem_range.mp hjmem)), hA⟩⟩
      · intro hfirst
        rcases Set.mem_iUnion.mp hfirst with ⟨j, hj⟩
        rcases Set.mem_iUnion.mp hj with ⟨hjmem, hA⟩
        refine ⟨j, ?_, hA.2⟩
        simpa using hjmem
end LISPowerLaw.Proofs.Lemma25

end
