module

public import LISPowerLaw.Proofs.BridgeLaw.BrownianGridPath
public import LISPowerLaw.Proofs.BridgeLaw.PathMaximum
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Moments.SubGaussian

/-! First-crossing endpoint reflection on a finite sampled path. -/

@[expose] public section

open MeasureTheory
open ProbabilityTheory
open Filter Topology
open scoped NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

/-- A finite path first reaches `x` at grid index `τ`. -/
def gridFirstCrossingAt {n : ℕ} (x : ℝ) (τ : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) : Prop :=
  x ≤ p τ ∧ ∀ j, j < τ → p j < x

/-- Grid reflection leaves all path values through the reflection time unchanged. -/
theorem gridReflectPath_eq_of_le {n : ℕ} (τ : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (hk : k ≤ τ) :
    gridReflectPath τ p k = p k := by
  by_cases h : τ.val ≤ k.val
  · have heq : τ = k := Fin.ext (Nat.le_antisymm h (Fin.le_iff_val_le_val.mp hk))
    simp [gridReflectPath, heq]
    ring
  · simp [gridReflectPath, h]

/-- After the reflection time, a path value is reflected about the value at that time. -/
theorem gridReflectPath_eq_of_ge {n : ℕ} (τ : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (hk : τ ≤ k) :
    gridReflectPath τ p k = 2 * p τ - p k := by
  simp [gridReflectPath, Fin.le_iff_val_le_val.mp hk]

/-- Reflection preserves the first-crossing event and reflects the terminal endpoint. -/
theorem gridReflectPath_firstCrossing_endpoint {n : ℕ} (x y : ℝ)
    (τ : Fin (n + 1)) (p : Fin (n + 1) → ℝ) (hτn : τ ≤ Fin.last n) :
    (gridFirstCrossingAt x τ p ∧ p (Fin.last n) ≤ y) ↔
      (gridFirstCrossingAt x τ (gridReflectPath τ p) ∧
        2 * gridReflectPath τ p τ - y ≤ gridReflectPath τ p (Fin.last n)) := by
  have hfirst : gridFirstCrossingAt x τ (gridReflectPath τ p) =
      gridFirstCrossingAt x τ p := by
    apply propext
    constructor <;> intro h
    · rcases h with ⟨hc, hb⟩
      refine ⟨?_, ?_⟩
      · simpa [gridReflectPath_eq_of_le τ p τ le_rfl] using hc
      · intro j hj
        simpa [gridReflectPath_eq_of_le τ p j hj.le] using hb j hj
    · rcases h with ⟨hc, hb⟩
      refine ⟨?_, ?_⟩
      · simpa [gridReflectPath_eq_of_le τ p τ le_rfl] using hc
      · intro j hj
        simpa [gridReflectPath_eq_of_le τ p j hj.le] using hb j hj
  rw [hfirst]
  constructor
  · rintro ⟨hc, hend⟩
    refine ⟨hc, ?_⟩
    rw [gridReflectPath_eq_of_le τ p τ le_rfl,
      gridReflectPath_eq_of_ge τ p (Fin.last n) hτn]
    linarith
  · rintro ⟨hc, hend⟩
    refine ⟨hc, ?_⟩
    rw [gridReflectPath_eq_of_le τ p τ le_rfl,
      gridReflectPath_eq_of_ge τ p (Fin.last n) hτn] at hend
    linarith

/-- The lower-endpoint first-crossing event on a finite grid is measurable. -/
theorem measurableSet_gridFirstCrossing_lower {n : ℕ} (x y : ℝ)
    (τ : Fin (n + 1)) :
    MeasurableSet {p : Fin (n + 1) → ℝ |
      gridFirstCrossingAt x τ p ∧ p (Fin.last n) ≤ y} := by
  simp only [gridFirstCrossingAt]
  measurability

/-- The reflected-endpoint first-crossing event on a finite grid is measurable. -/
theorem measurableSet_gridFirstCrossing_reflected {n : ℕ} (x y : ℝ)
    (τ : Fin (n + 1)) :
    MeasurableSet {p : Fin (n + 1) → ℝ |
      gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)} := by
  simp only [gridFirstCrossingAt]
  measurability

/-- For a finite path law invariant under reflection at `τ`, the lower endpoint event at the
first crossing equals the reflected endpoint event. -/
theorem measure_gridFirstCrossing_endpoint {n : ℕ}
    (μ : Measure (Fin (n + 1) → ℝ)) (x y : ℝ) (τ : Fin (n + 1))
    (hreflect : μ.map (gridReflectPath τ) = μ) :
    μ {p : Fin (n + 1) → ℝ |
        gridFirstCrossingAt x τ p ∧ p (Fin.last n) ≤ y} =
      μ {p : Fin (n + 1) → ℝ |
        gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)} := by
  let E : Set (Fin (n + 1) → ℝ) :=
    {p | gridFirstCrossingAt x τ p ∧ p (Fin.last n) ≤ y}
  let E' : Set (Fin (n + 1) → ℝ) :=
    {p | gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)}
  have hpre : (gridReflectPath τ) ⁻¹' E' = E := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, E']
    exact (gridReflectPath_firstCrossing_endpoint x y τ p (Fin.le_last _)).symm
  calc
    μ E = μ ((gridReflectPath τ) ⁻¹' E') := by rw [hpre]
    _ = (μ.map (gridReflectPath τ)) E' := by
      symm
      exact Measure.map_apply (measurable_gridReflectPath τ)
        (measurableSet_gridFirstCrossing_reflected x y τ)
    _ = μ E' := by rw [hreflect]
/-- Any finite grid path that reaches a level has a first grid index where it reaches that level. -/
theorem exists_gridFirstCrossingAt {n : ℕ} (x : ℝ) (p : Fin (n + 1) → ℝ)
    (hcross : ∃ k, x ≤ p k) : ∃ τ, gridFirstCrossingAt x τ p := by
  let f : ℕ → ℝ := fun m => p ⟨min m n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hnat : ∃ m, m ≤ n ∧ x ≤ f m := by
    obtain ⟨k, hk⟩ := hcross
    have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    refine ⟨k.val, hkn, ?_⟩
    simpa [f, Nat.min_eq_left hkn] using hk
  obtain ⟨m, hmn, hxm, hbefore⟩ := exists_discrete_first_crossing n f x hnat
  let τ : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hmn⟩
  refine ⟨τ, ?_⟩
  constructor
  · simpa [τ, f, Nat.min_eq_left hmn] using hxm
  · intro k hkm
    have hkm' : k.val < m := Fin.lt_def.mp hkm
    have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    have hlow := hbefore k.val hkm' hkn
    simpa [f, Nat.min_eq_left hkn] using hlow

/-- The first-crossing index is unique. -/
theorem gridFirstCrossingAt_unique {n : ℕ} (x : ℝ) {τ σ : Fin (n + 1)}
    {p : Fin (n + 1) → ℝ} (hτ : gridFirstCrossingAt x τ p)
    (hσ : gridFirstCrossingAt x σ p) : τ = σ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge hτ.1 (hσ.2 τ hlt)
  · exact not_lt_of_ge hσ.1 (hτ.2 σ hgt)

/-- At a positive first-crossing index, the overshoot is bounded by the absolute increment
immediately before that index. -/
theorem gridPath_firstCrossing_overshoot {n : ℕ} (x : ℝ) (v : Fin n → ℝ)
    (τ : Fin (n + 1)) (hτpos : 0 < τ.val)
    (hτ : gridFirstCrossingAt x τ (gridPathOfIncrements v)) :
    ∃ i : Fin n, i.succ = τ ∧
      gridPathOfIncrements v τ - x ≤ |v i| := by
  let i : Fin n := ⟨τ.val - 1, by omega⟩
  have hisucc : i.succ = τ := by
    apply Fin.ext
    simp [i]
    omega
  have hiprev : i.castSucc < τ := by
    rw [← hisucc]
    apply Fin.lt_def.mpr
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hbefore := hτ.2 i.castSucc hiprev
  have hstep := gridPathOfIncrements_succ v i
  refine ⟨i, hisucc, ?_⟩
  rw [← hisucc]
  linarith [hbefore, hstep, le_abs_self (v i)]

/-- If every grid increment is at most `ε` in absolute value, the first crossing height is at most
`x + ε`. -/
theorem gridPath_firstCrossing_le_add {n : ℕ} {x ε : ℝ} (hx : 0 ≤ x)
    (hε : 0 ≤ ε) (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ ε)
    (τ : Fin (n + 1))
    (hτ : gridFirstCrossingAt x τ (gridPathOfIncrements v)) :
    gridPathOfIncrements v τ ≤ x + ε := by
  by_cases hτpos : 0 < τ.val
  · obtain ⟨i, _hisucc, hovershoot⟩ :=
      gridPath_firstCrossing_overshoot x v τ hτpos hτ
    linarith [hv i]
  · have hτzero : τ = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_not_pos (by exact_mod_cast hτpos)
    have hzero : gridPathOfIncrements v τ = 0 := by
      rw [hτzero]
      exact gridPathOfIncrements_zero v
    rw [hzero]
    have hxzero : x = 0 := by
      have hcross := hτ.1
      rw [hzero] at hcross
      linarith
    rw [hxzero]
    simpa using hε

/-- The reflected endpoint event is trapped between two terminal threshold events, with error
controlled by the largest grid increment. -/
theorem gridPath_reflected_endpoint_bounds {n : ℕ} {x y ε : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ x) (hε : 0 ≤ ε) (v : Fin n → ℝ)
    (hv : ∀ i, |v i| ≤ ε) :
    (∀ τ : Fin (n + 1),
      gridFirstCrossingAt x τ (gridPathOfIncrements v) →
        2 * gridPathOfIncrements v τ - y ≤ gridPathOfIncrements v (Fin.last n) →
          2 * x - y ≤ gridPathOfIncrements v (Fin.last n)) ∧
    (2 * x + 2 * ε - y ≤ gridPathOfIncrements v (Fin.last n) →
      ∃ τ : Fin (n + 1),
        gridFirstCrossingAt x τ (gridPathOfIncrements v) ∧
        2 * gridPathOfIncrements v τ - y ≤ gridPathOfIncrements v (Fin.last n)) := by
  constructor
  · intro τ hτ hreflection
    linarith [hτ.1]
  · intro hend
    have hcross : x ≤ gridPathOfIncrements v (Fin.last n) := by
      linarith
    obtain ⟨τ, hτ⟩ := exists_gridFirstCrossingAt x (gridPathOfIncrements v)
      ⟨Fin.last n, hcross⟩
    have hbound := gridPath_firstCrossing_le_add hx hε v hv τ hτ
    refine ⟨τ, hτ, ?_⟩
    linarith

/-- Splitting a crossing event by its unique first index, reflection at each index converts its
endpoint threshold to the path's crossing height. -/
theorem measure_gridMax_endpoint_eq_firstCrossing_reflected {n : ℕ}
    (μ : Measure (Fin (n + 1) → ℝ)) (x y : ℝ)
    (hreflect : ∀ τ : Fin (n + 1), μ.map (gridReflectPath τ) = μ) :
    μ {p : Fin (n + 1) → ℝ | (∃ k, x ≤ p k) ∧ p (Fin.last n) ≤ y} =
      μ (⋃ τ ∈ (Finset.univ : Finset (Fin (n + 1))),
        {p : Fin (n + 1) → ℝ |
          gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)}) := by
  let E : Fin (n + 1) → Set (Fin (n + 1) → ℝ) :=
    fun τ => {p | gridFirstCrossingAt x τ p ∧ p (Fin.last n) ≤ y}
  let F : Fin (n + 1) → Set (Fin (n + 1) → ℝ) :=
    fun τ => {p | gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)}
  have hleft : {p : Fin (n + 1) → ℝ | (∃ k, x ≤ p k) ∧ p (Fin.last n) ≤ y} =
      ⋃ τ ∈ (Finset.univ : Finset (Fin (n + 1))), E τ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ]
    simp only [exists_true_left]
    constructor
    · rintro ⟨⟨k, hk⟩, hend⟩
      obtain ⟨τ, hτ⟩ := exists_gridFirstCrossingAt x p ⟨k, hk⟩
      exact ⟨τ, ⟨hτ, hend⟩⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨⟨τ, hτ.1.1⟩, hτ.2⟩
  have hdisjE : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1)))) E := by
    rw [Set.pairwiseDisjoint_iff]
    intro τ ht σ hs hne
    rcases hne with ⟨p, hp, hq⟩
    exact gridFirstCrossingAt_unique x hp.1 hq.1
  have hdisjF : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1)))) F := by
    rw [Set.pairwiseDisjoint_iff]
    intro τ ht σ hs hne
    rcases hne with ⟨p, hp, hq⟩
    exact gridFirstCrossingAt_unique x hp.1 hq.1
  calc
    μ {p : Fin (n + 1) → ℝ | (∃ k, x ≤ p k) ∧ p (Fin.last n) ≤ y} =
        ∑ τ ∈ (Finset.univ : Finset (Fin (n + 1))), μ (E τ) := by
      rw [hleft, measure_biUnion_finset hdisjE]
      · exact fun τ hτ => measurableSet_gridFirstCrossing_lower x y τ
    _ = ∑ τ ∈ (Finset.univ : Finset (Fin (n + 1))), μ (F τ) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      exact measure_gridFirstCrossing_endpoint μ x y τ (hreflect τ)
    _ = μ (⋃ τ ∈ (Finset.univ : Finset (Fin (n + 1))), F τ) := by
      symm
      exact measure_biUnion_finset hdisjF fun τ hτ =>
        measurableSet_gridFirstCrossing_reflected x y τ

/-- Reflection at the first crossing bounds a finite-grid maximum event by the terminal upper
tail at the reflected level. -/
theorem measure_gridMax_endpoint_le_terminal_upper {n : ℕ}
    (μ : Measure (Fin (n + 1) → ℝ)) (x y : ℝ)
    (hreflect : ∀ τ : Fin (n + 1), μ.map (gridReflectPath τ) = μ) :
    μ {p : Fin (n + 1) → ℝ | (∃ k, x ≤ p k) ∧ p (Fin.last n) ≤ y} ≤
      μ {p : Fin (n + 1) → ℝ | 2 * x - y ≤ p (Fin.last n)} := by
  rw [measure_gridMax_endpoint_eq_firstCrossing_reflected μ x y hreflect]
  apply measure_mono
  intro p hp
  simp only [Set.mem_iUnion, Finset.mem_univ] at hp
  rcases hp with ⟨τ, _, hpτ⟩
  change gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n) at hpτ
  rcases hpτ with ⟨hfirst, hend⟩
  change 2 * x - y ≤ p (Fin.last n)
  linarith [hfirst.1]

/-- For Brownian samples on any monotone finite grid, a maximum event with a lower endpoint is
bounded by the upper tail of the centered terminal sample. -/
theorem measure_brownian_grid_max_lower_le_centered_terminal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (x y : ℝ) :
    P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
        W (t (Fin.last n)) ω - W (t 0) ω ≤ y} ≤
      P {ω | 2 * x - y ≤ W (t (Fin.last n)) ω - W (t 0) ω} := by
  let path : Ω → Fin (n + 1) → ℝ := fun ω i => W (t i) ω - W (t 0) ω
  let ν : Measure (Fin (n + 1) → ℝ) :=
    (Measure.pi fun i : Fin n => gaussianReal 0
      (nnDist (t i.succ).val (t i.castSucc).val)).map gridPathOfIncrements
  have hbase := hasLaw_brownian_grid_path_centered hW n t ht
  have hreflect (τ : Fin (n + 1)) : ν.map (gridReflectPath τ) = ν := by
    let μ : Fin n → Measure ℝ := fun i =>
      gaussianReal 0 (nnDist (t i.succ).val (t i.castSucc).val)
    have hsymm (i : Fin n) : (μ i).map (fun z : ℝ => -z) = μ i := by
      dsimp [μ]
      simpa using (gaussianReal_map_neg (μ := 0)
        (v := nnDist (t i.succ).val (t i.castSucc).val))
    simpa [ν, μ] using map_gridPathOfIncrements_reflect τ μ hsymm
  have hgrid := measure_gridMax_endpoint_le_terminal_upper ν x y hreflect
  have hA : MeasurableSet {p : Fin (n + 1) → ℝ |
      (∃ k, x ≤ p k) ∧ p (Fin.last n) ≤ y} := by measurability
  have hB : MeasurableSet {p : Fin (n + 1) → ℝ |
      2 * x - y ≤ p (Fin.last n)} := by measurability
  have hAlaw := hbase.measure_eq hA
  have hBlaw := hbase.measure_eq hB
  calc
    P {ω | (∃ k : Fin (n + 1), x ≤ path ω k) ∧ path ω (Fin.last n) ≤ y} =
        ν {p : Fin (n + 1) → ℝ | (∃ k, x ≤ p k) ∧ p (Fin.last n) ≤ y} := by
      simpa [path, ν] using hAlaw
    _ ≤ ν {p : Fin (n + 1) → ℝ | 2 * x - y ≤ p (Fin.last n)} := hgrid
    _ = P {ω | 2 * x - y ≤ path ω (Fin.last n)} := by
      symm
      simpa [path, ν] using hBlaw

/-- The finite-grid reflection upper bound has the standard Gaussian terminal tail when the grid
spans the unit time interval. -/
theorem measure_brownian_grid_max_lower_le_gaussian_tail {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (ht0 : t 0 = 0) (htlast : t (Fin.last n) = 1) (x y : ℝ) :
    P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
        W (t (Fin.last n)) ω - W (t 0) ω ≤ y} ≤
      gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
  have hbound := measure_brownian_grid_max_lower_le_centered_terminal hW n t ht x y
  have hcenter : P {ω | 2 * x - y ≤ W (t (Fin.last n)) ω - W (t 0) ω} =
      gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
    have hset : {ω | 2 * x - y ≤ W (t (Fin.last n)) ω - W (t 0) ω} =ᵐ[P]
        {ω | 2 * x - y ≤ W 1 ω} := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hzero
      simp [ht0, htlast, hzero]
    rw [measure_congr hset]
    exact (hW.hasLaw_eval 1).measure_eq measurableSet_Ici
  rw [hcenter] at hbound
  exact hbound

/-- Brownian grid maximum probabilities decompose into reflected endpoint events at their first
crossing indices. -/
theorem measure_brownian_grid_max_lower_eq_firstCrossing_reflected
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (x y : ℝ) :
    P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
        W (t (Fin.last n)) ω - W (t 0) ω ≤ y} =
      P {ω | ∃ τ : Fin (n + 1),
        gridFirstCrossingAt x τ
          (fun i : Fin (n + 1) => W (t i) ω - W (t 0) ω) ∧
        2 * (W (t τ) ω - W (t 0) ω) - y ≤
          W (t (Fin.last n)) ω - W (t 0) ω} := by
  let path : Ω → Fin (n + 1) → ℝ := fun ω i => W (t i) ω - W (t 0) ω
  let ν : Measure (Fin (n + 1) → ℝ) :=
    (Measure.pi fun i : Fin n => gaussianReal 0
      (nnDist (t i.succ).val (t i.castSucc).val)).map gridPathOfIncrements
  have hbase := hasLaw_brownian_grid_path_centered hW n t ht
  have hreflect (τ : Fin (n + 1)) : ν.map (gridReflectPath τ) = ν := by
    let μ : Fin n → Measure ℝ := fun i =>
      gaussianReal 0 (nnDist (t i.succ).val (t i.castSucc).val)
    have hsymm (i : Fin n) : (μ i).map (fun z : ℝ => -z) = μ i := by
      dsimp [μ]
      simpa using (gaussianReal_map_neg (μ := 0)
        (v := nnDist (t i.succ).val (t i.castSucc).val))
    simpa [ν, μ] using map_gridPathOfIncrements_reflect τ μ hsymm
  let L : Set (Fin (n + 1) → ℝ) :=
    {p | (∃ k : Fin (n + 1), x ≤ p k) ∧ p (Fin.last n) ≤ y}
  let R : Set (Fin (n + 1) → ℝ) :=
    {p | ∃ τ : Fin (n + 1),
      gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)}
  have hL : MeasurableSet L := by
    dsimp [L]
    measurability
  have hReq : R = ⋃ τ ∈ (Finset.univ : Finset (Fin (n + 1))),
      {p : Fin (n + 1) → ℝ |
        gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)} := by
    ext p
    simp [R]
  have hR : MeasurableSet R := by
    rw [hReq]
    apply MeasurableSet.iUnion
    intro τ
    apply MeasurableSet.iUnion
    intro hτ
    simpa using measurableSet_gridFirstCrossing_reflected x y τ
  have hresult := measure_gridMax_endpoint_eq_firstCrossing_reflected ν x y hreflect
  have hresult' : ν L = ν R := by
    calc
      ν L = ν (⋃ τ ∈ (Finset.univ : Finset (Fin (n + 1))),
          {p : Fin (n + 1) → ℝ |
            gridFirstCrossingAt x τ p ∧ 2 * p τ - y ≤ p (Fin.last n)}) := by
        simpa [L] using hresult
      _ = ν R := by rw [← hReq]
  have hLlaw := hbase.measure_eq hL
  have hRlaw := hbase.measure_eq hR
  calc
    P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
        W (t (Fin.last n)) ω - W (t 0) ω ≤ y} = ν L := by
      simpa [path, L, ν] using hLlaw
    _ = ν R := hresult'
    _ = P {ω | path ω ∈ R} := by
      symm
      simpa [path, R, ν] using hRlaw

/-- A finite-grid lower reflection estimate loses only the probability that some Brownian grid
increment exceeds the chosen overshoot tolerance. -/
theorem measure_brownian_grid_gaussian_tail_le_max_lower_add_bad_increment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (x y ε : ℝ)
    (hx : 0 ≤ x) (hy : y ≤ x) (hε : 0 ≤ ε) :
    P {ω | 2 * x + 2 * ε - y ≤
        W (t (Fin.last n)) ω - W (t 0) ω} ≤
      P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
      P {ω | ∃ i : Fin n,
        ε < |W (t i.succ) ω - W (t i.castSucc) ω|} := by
  let A : Set Ω := {ω | (∃ k : Fin (n + 1),
      x ≤ W (t k) ω - W (t 0) ω) ∧
      W (t (Fin.last n)) ω - W (t 0) ω ≤ y}
  let R : Set Ω := {ω | ∃ τ : Fin (n + 1),
      gridFirstCrossingAt x τ
        (fun i : Fin (n + 1) => W (t i) ω - W (t 0) ω) ∧
      2 * (W (t τ) ω - W (t 0) ω) - y ≤
        W (t (Fin.last n)) ω - W (t 0) ω}
  let H : Set Ω := {ω | 2 * x + 2 * ε - y ≤
      W (t (Fin.last n)) ω - W (t 0) ω}
  let Bad : Set Ω := {ω | ∃ i : Fin n,
      ε < |W (t i.succ) ω - W (t i.castSucc) ω|}
  have hRA : P R = P A := by
    symm
    exact measure_brownian_grid_max_lower_eq_firstCrossing_reflected hW n t ht x y
  have hsubset : H ⊆ R ∪ Bad := by
    intro ω hω
    by_cases hgood : ∀ i : Fin n,
        |W (t i.succ) ω - W (t i.castSucc) ω| ≤ ε
    · left
      let v : Fin n → ℝ := fun i => W (t i.succ) ω - W (t i.castSucc) ω
      have hv : ∀ i, |v i| ≤ ε := hgood
      change 2 * x + 2 * ε - y ≤ W (t (Fin.last n)) ω - W (t 0) ω at hω
      have hlast : 2 * x + 2 * ε - y ≤ gridPathOfIncrements v (Fin.last n) := by
        rw [gridPathOfBrownianIncrements_eq_sample t ω (Fin.last n)]
        exact hω
      have hgrid := gridPath_reflected_endpoint_bounds hx hy hε v hv
      obtain ⟨τ, hτ, hend⟩ := hgrid.2 hlast
      have hpath : gridPathOfIncrements v =
          (fun i : Fin (n + 1) => W (t i) ω - W (t 0) ω) := by
        funext i
        simpa [v] using gridPathOfBrownianIncrements_eq_sample t ω i
      rw [hpath] at hτ hend
      change ω ∈ R
      simp only [R, Set.mem_ofPred_eq]
      refine ⟨τ, ?_⟩
      constructor
      · exact hτ
      · exact hend
    · right
      push Not at hgood
      obtain ⟨i, hi⟩ := hgood
      exact ⟨i, hi⟩
  calc
    P H ≤ P (R ∪ Bad) := measure_mono hsubset
    _ ≤ P R + P Bad := measure_union_le _ _
    _ = P A + P Bad := by rw [hRA]

/-- The probability of any oversized Brownian grid increment is bounded by the sum of its
individual Gaussian increment tails. -/
theorem measure_brownian_grid_bad_increment_le_sum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ε : ℝ) :
    P {ω | ∃ i : Fin n,
      ε < |W (t i.succ) ω - W (t i.castSucc) ω|} ≤
      ∑ i : Fin n, gaussianReal 0
        (nnDist (t i.succ).val (t i.castSucc).val)
        {z : ℝ | ε < |z|} := by
  let E : Fin n → Set Ω := fun i =>
    {ω | ε < |W (t i.succ) ω - W (t i.castSucc) ω|}
  have hunion : {ω | ∃ i : Fin n,
      ε < |W (t i.succ) ω - W (t i.castSucc) ω|} = ⋃ i, E i := by
    ext ω
    simp [E]
  calc
    P {ω | ∃ i : Fin n,
        ε < |W (t i.succ) ω - W (t i.castSucc) ω|} = P (⋃ i, E i) := by
      rw [hunion]
    _ ≤ ∑ i : Fin n, P (E i) := measure_iUnion_fintype_le P E
    _ = ∑ i : Fin n, gaussianReal 0
        (nnDist (t i.succ).val (t i.castSucc).val) {z : ℝ | ε < |z|} := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlaw := hW.toIsPreBrownianReal.hasLaw_sub (t i.succ) (t i.castSucc)
      exact hlaw.measure_eq (measurableSet_Ioi.preimage continuous_abs.measurable)

/-- A centered Gaussian's two-sided tail is bounded by its sub-Gaussian Chernoff estimate. -/
theorem gaussianReal_abs_tail_le_exp {v : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 v).real {z : ℝ | ε < |z|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hsub : HasSubgaussianMGF id v (gaussianReal 0 v) := by
    refine ⟨?_, ?_⟩
    · intro t
      simpa [Function.id_def] using
        (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
    · intro t
      have heq : mgf id (gaussianReal 0 v) t =
          Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2) := by
        simpa only [Function.id_def] using
          congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) t
      rw [heq]
      simp
  have hpos := hsub.measure_ge_le hε
  have hneg := hsub.neg.measure_ge_le hε
  let A : Set ℝ := {z | ε ≤ z}
  let B : Set ℝ := {z | ε ≤ -z}
  have hsubset : {z : ℝ | ε < |z|} ⊆ A ∪ B := by
    intro z hz
    change ε < |z| at hz
    by_cases hz0 : 0 ≤ z
    · left
      change ε ≤ z
      rw [abs_of_nonneg hz0] at hz
      linarith
    · right
      change ε ≤ -z
      rw [abs_of_nonpos (le_of_not_ge hz0)] at hz
      linarith
  have hA : (gaussianReal 0 v).real A ≤ Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
    simpa [A, Function.id_def] using hpos
  have hB : (gaussianReal 0 v).real B ≤ Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
    simpa [B, Function.id_def] using hneg
  calc
    (gaussianReal 0 v).real {z : ℝ | ε < |z|} ≤
        (gaussianReal 0 v).real (A ∪ B) := measureReal_mono hsubset
    _ ≤ (gaussianReal 0 v).real A + (gaussianReal 0 v).real B :=
      measureReal_union_le A B
    _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by linarith

/-- The corresponding Gaussian tail estimate in `ENNReal` form. -/
theorem gaussianReal_abs_tail_le_ofReal {v : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianReal 0 v {z : ℝ | ε < |z|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ)))) := by
  have hfinite : gaussianReal 0 v {z : ℝ | ε < |z|} ≠ ⊤ := by finiteness
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal (gaussianReal_abs_tail_le_exp hε)

/-- A standard Gaussian assigns the same mass to strict and non-strict upper tails. -/
theorem gaussianReal_Ioi_eq_Ici (a : ℝ) :
    gaussianReal 0 1 (Set.Ioi a) = gaussianReal 0 1 (Set.Ici a) := by
  have hnull : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hne : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ a := by
    rw [ae_iff]
    simp [hnull.measure_singleton]
  have hset : {z : ℝ | a < z} =ᵐ[gaussianReal 0 1] {z : ℝ | a ≤ z} := by
    filter_upwards [hne] with z hz
    constructor
    · exact fun h => h.le
    · exact fun h => lt_of_le_of_ne h (Ne.symm hz)
  exact measure_congr hset
/-- On a unit-time grid, the finite maximum probability is bounded below by the reflected Gaussian
tail minus a sum of increment-tail errors. -/
theorem gaussian_tail_le_brownian_grid_max_lower_add_increment_tails
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (ht0 : t 0 = 0) (htlast : t (Fin.last n) = 1)
    (x y ε : ℝ) (hx : 0 ≤ x) (hy : y ≤ x) (hε : 0 ≤ ε) :
    gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
      P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
      ∑ i : Fin n, gaussianReal 0
        (nnDist (t i.succ).val (t i.castSucc).val) {z : ℝ | ε < |z|} := by
  have hlower := measure_brownian_grid_gaussian_tail_le_max_lower_add_bad_increment
    hW n t ht x y ε hx hy hε
  have hcenter : P {ω | 2 * x + 2 * ε - y ≤
      W (t (Fin.last n)) ω - W (t 0) ω} =
      gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) := by
    have hset : {ω | 2 * x + 2 * ε - y ≤
        W (t (Fin.last n)) ω - W (t 0) ω} =ᵐ[P]
        {ω | 2 * x + 2 * ε - y ≤ W 1 ω} := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hzero
      simp [ht0, htlast, hzero]
    rw [measure_congr hset]
    exact (hW.hasLaw_eval 1).measure_eq measurableSet_Ici
  rw [hcenter] at hlower
  calc
    gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
        P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
        P {ω | ∃ i : Fin n,
          ε < |W (t i.succ) ω - W (t i.castSucc) ω|} := hlower
    _ ≤ P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
        ∑ i : Fin n, gaussianReal 0
          (nnDist (t i.succ).val (t i.castSucc).val) {z : ℝ | ε < |z|} := by
      gcongr
      exact measure_brownian_grid_bad_increment_le_sum hW n t ε

/-- The preceding finite-grid lower bound with the increment errors written explicitly as
Chernoff exponentials. -/
theorem gaussian_tail_le_brownian_grid_max_lower_add_exp_errors
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (ht0 : t 0 = 0) (htlast : t (Fin.last n) = 1)
    (x y ε : ℝ) (hx : 0 ≤ x) (hy : y ≤ x) (hε : 0 ≤ ε) :
    gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
      P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
      ∑ i : Fin n, ENNReal.ofReal
        (2 * Real.exp (-ε ^ 2 /
          (2 * (nnDist (t i.succ).val (t i.castSucc).val : ℝ)))) := by
  have hbase := gaussian_tail_le_brownian_grid_max_lower_add_increment_tails
    hW n t ht ht0 htlast x y ε hx hy hε
  calc
    gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
        P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
        ∑ i : Fin n, gaussianReal 0
          (nnDist (t i.succ).val (t i.castSucc).val)
          {z : ℝ | ε < |z|} := hbase
    _ ≤ P {ω | (∃ k : Fin (n + 1), x ≤ W (t k) ω - W (t 0) ω) ∧
          W (t (Fin.last n)) ω - W (t 0) ω ≤ y} +
        ∑ i : Fin n, ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 /
            (2 * (nnDist (t i.succ).val (t i.castSucc).val : ℝ)))) := by
      gcongr
      exact gaussianReal_abs_tail_le_ofReal hε

/-- A linear factor is dominated by any fixed negative exponential along the naturals. -/
theorem tendsto_nat_mul_exp_neg_mul_atTop_nhds_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-c * n)) atTop (nhds 0) := by
  have hn : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hn
  have h' : Tendsto
      (fun n : ℕ => c⁻¹ * ((c * (n : ℝ)) ^ (1 : ℕ) *
        Real.exp (-(c * (n : ℝ))))) atTop (nhds 0) :=
    by simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c⁻¹) atTop (nhds c⁻¹)).mul h
  have heq : (fun n : ℕ => (n : ℝ) * Real.exp (-c * n)) =
      fun n : ℕ => c⁻¹ * ((c * (n : ℝ)) ^ (1 : ℕ) * Real.exp (-(c * (n : ℝ)))) := by
    funext n
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp
  rw [heq]
  exact h'

/-- The corresponding equal-step Chernoff error, as an `ENNReal` mass, tends to zero. -/
theorem tendsto_nat_smul_ofReal_exp_neg_mul_atTop_nhds_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => n • ENNReal.ofReal
      (2 * Real.exp (-c * (n : ℝ)))) atTop (nhds 0) := by
  have hreal := tendsto_nat_mul_exp_neg_mul_atTop_nhds_zero hc
  have hreal' : Tendsto
      (fun n : ℕ => (n : ℝ) * (2 * Real.exp (-c * (n : ℝ)))) atTop (nhds 0) := by
    convert hreal.const_mul 2 using 1
    · funext n
      ring
    · simp
  have hENN := ENNReal.tendsto_ofReal hreal'
  have heq : (fun n : ℕ => n • ENNReal.ofReal
      (2 * Real.exp (-c * (n : ℝ)))) =
      fun n : ℕ => ENNReal.ofReal
        ((n : ℝ) * (2 * Real.exp (-c * (n : ℝ)))) := by
    funext n
    rw [← ENNReal.ofReal_nsmul]
    congr 1
    simp [nsmul_eq_mul]
  rw [heq]
  simpa using hENN

/-- The same Chernoff error tends to zero when the number of equal time steps is `n + 1`. -/
theorem tendsto_nat_succ_smul_ofReal_exp_neg_mul_atTop_nhds_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n + 1) • ENNReal.ofReal
      (2 * Real.exp (-c * ((n + 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id
  have h := tendsto_nat_smul_ofReal_exp_neg_mul_atTop_nhds_zero hc |>.comp hs
  convert h using 1
  funext n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

/-- For equal partitions of `[0,1]`, the sum of increment Chernoff errors tends to zero at any
fixed positive tolerance. -/
theorem tendsto_uniform_partition_increment_error {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n + 1) • ENNReal.ofReal
      (2 * Real.exp (-ε ^ 2 /
        (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)))))) atTop (nhds 0) := by
  have hc : 0 < ε ^ 2 / 2 := by positivity
  have h := tendsto_nat_succ_smul_ofReal_exp_neg_mul_atTop_nhds_zero hc
  have harg (n : ℕ) : -ε ^ 2 / (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) =
      -(ε ^ 2 / 2) * ((n + 1 : ℕ) : ℝ) := by
    have hn : (n + 1 : ℕ) ≠ 0 := by omega
    have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  convert h using 1
  funext n
  rw [harg n]

end LISPowerLaw.Proofs.BridgeLaw

end
