module

public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import LISPowerLaw.Proofs.Brownian.KCGrid
public import LISPowerLaw.Proofs.Brownian.KCChaining
public import LISPowerLaw.Proofs.Brownian.KCGoodSet

@[expose] public section

namespace LISPowerLaw.Proofs.Brownian

open Filter Topology
open scoped NNReal

/-- A uniformly continuous real function on a dense set extends continuously to the full space. -/
theorem exists_continuous_dense_extension {X : Type*} [UniformSpace X] {D : Set X}
    (hD : Dense D) (f : D → ℝ) (hf : UniformContinuous f) :
    ∃ F : X → ℝ, Continuous F ∧ ∀ x : D, F x = f x := by
  refine ⟨hD.extend f, (hD.uniformContinuous_extend hf).continuous, ?_⟩
  intro x
  exact hD.extend_of_ind hf x

/-- Continuous extensions agreeing on a dense source agree everywhere. -/
theorem continuous_eq_of_eq_on_dense {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : Dense D) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x ∈ D, f x = g x) : f = g := by
  apply DenseRange.equalizer hD.denseRange_subtypeVal hf hg
  funext x
  exact hfg x x.property

/-- Extend the uniformly continuous path on a bounded dyadic grid to its full horizon. -/
theorem exists_continuous_dyadic_horizon_extension (N : ℕ)
    (f : dyadicHorizonGrid N → ℝ) (hf : UniformContinuous f) :
    ∃ F : Set.Icc (0 : ℝ≥0) N → ℝ, Continuous F ∧
      ∀ x : dyadicHorizonGrid N, F x = f x := by
  exact exists_continuous_dense_extension (dyadicHorizonGrid_dense N) f hf

/-- Eventual increment control supplies a continuous extension on one bounded horizon. -/
theorem exists_continuous_horizon_extension_of_increment_control {N n₀ : ℕ} {γ : ℝ}
    (hγ : 0 < γ) {f : ℝ≥0 → ℝ}
    (hinc : ∀ n ≥ n₀, ∀ k < N * 2 ^ n,
      dist (f (dyadicPoint n (k + 1))) (f (dyadicPoint n k)) ≤
        dyadicIncrementThreshold γ n) :
    ∃ F : Set.Icc (0 : ℝ≥0) N → ℝ, Continuous F ∧
      ∀ x : dyadicHorizonGrid N, F x = f x.1.1 := by
  let fd : dyadicHorizonGrid N → ℝ := fun x => f x.1.1
  obtain ⟨F, hF, heq⟩ := exists_continuous_dyadic_horizon_extension N fd
    (dyadic_uniformContinuous_of_increment_control hγ hinc)
  exact ⟨F, hF, fun x => by simpa [fd] using heq x⟩

/-- The natural inclusion of a smaller horizon interval into a larger one. -/
def dyadicHorizonInclusion {N M : ℕ} (hNM : N ≤ M)
    (x : Set.Icc (0 : ℝ≥0) N) : Set.Icc (0 : ℝ≥0) M :=
  ⟨x.1, x.2.1, le_trans x.2.2 (by exact_mod_cast hNM)⟩

/-- Continuous extensions from nested dyadic horizons agree on the smaller interval. -/
theorem continuous_horizon_extensions_compatible {N M : ℕ} (hNM : N ≤ M)
    {f : ℝ≥0 → ℝ} {FN : Set.Icc (0 : ℝ≥0) N → ℝ}
    {FM : Set.Icc (0 : ℝ≥0) M → ℝ}
    (hFN : Continuous FN) (hFM : Continuous FM)
    (hFNgrid : ∀ x : dyadicHorizonGrid N, FN x.1 = f x.1.1)
    (hFMgrid : ∀ x : dyadicHorizonGrid M, FM x.1 = f x.1.1) :
    ∀ x, FN x = FM (dyadicHorizonInclusion hNM x) := by
  have hinc : Continuous (dyadicHorizonInclusion hNM) := by
    exact continuous_subtypeVal.subtype_mk fun x =>
      ⟨x.2.1, le_trans x.2.2 (by exact_mod_cast hNM)⟩
  have heq : FN = fun x => FM (dyadicHorizonInclusion hNM x) :=
    continuous_eq_of_eq_on_dense (dyadicHorizonGrid_dense N) hFN (hFM.comp hinc) (by
      intro x hx
      let dx : dyadicHorizonGrid N := ⟨x, hx⟩
      let dy : dyadicHorizonGrid M :=
        ⟨dyadicHorizonInclusion hNM x,
          dyadicGrid_mono hNM (show (x : ℝ≥0) ∈ dyadicGrid N from hx)⟩
      calc
        FN x = f dx.1.1 := by simpa [dx] using hFNgrid dx
        _ = f dy.1.1 := by rfl
        _ = FM dy.1 := (hFMgrid dy).symm)
  intro x
  exact congrFun heq x

/-- Compatible continuous extensions on every bounded integer horizon assemble into a path. -/
theorem exists_continuous_global_extension
    (F : ∀ N : ℕ, Set.Icc (0 : ℝ≥0) N → ℝ)
    (hF : ∀ N, Continuous (F N))
    (hcompat : ∀ N M (hNM : N ≤ M) x,
      F N x = F M (dyadicHorizonInclusion hNM x)) :
    ∃ f : ℝ≥0 → ℝ, Continuous f ∧
      ∀ N x, f x.1 = F N x := by
  let idx : ℝ≥0 → ℕ := fun x => ⌈x⌉₊
  let point (x : ℝ≥0) : Set.Icc (0 : ℝ≥0) (idx x) :=
    ⟨x, by positivity, Nat.le_ceil x⟩
  let f : ℝ≥0 → ℝ := fun x => F (idx x) (point x)
  have hvalue (N : ℕ) (x : Set.Icc (0 : ℝ≥0) N) :
      f x.1 = F N x := by
    change F (idx x.1) (point x.1) = F N x
    have hi : idx x.1 ≤ N := Nat.ceil_le.2 x.2.2
    have hcompat' := hcompat (idx x.1) N hi (point x.1)
    have hpoint : dyadicHorizonInclusion hi (point x.1) = x := by
      apply Subtype.ext
      rfl
    rw [hcompat', hpoint]
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let N := idx x + 1
    have hxN : x < (N : ℝ≥0) := by
      dsimp [N, idx]
      exact (Nat.le_ceil x).trans_lt (by norm_num)
    let clamp : ℝ≥0 → Set.Icc (0 : ℝ≥0) N := fun y =>
      ⟨min y N, by positivity, min_le_right y N⟩
    have hclamp : Continuous clamp := by
      exact (continuous_min.comp (continuous_id.prodMk continuous_const)).subtype_mk
        (fun y => ⟨by positivity, min_le_right y N⟩)
    let g : ℝ≥0 → ℝ := fun y => F N (clamp y)
    have hg : Continuous g := (hF N).comp hclamp
    have hlocal : ∀ᶠ y in 𝓝 x, f y = g y := by
      have hev : ∀ᶠ y in 𝓝 x, y < (N : ℝ≥0) :=
        Iio_mem_nhds hxN
      filter_upwards [hev] with y hy
      have hiy : idx y ≤ N := Nat.ceil_le.2 hy.le
      have hcompat' := hcompat (idx y) N hiy (point y)
      have hclampy : clamp y = ⟨y, by positivity, hy.le⟩ := by
        apply Subtype.ext
        simp [clamp, min_eq_left hy.le]
      have hpointy : dyadicHorizonInclusion hiy (point y) = clamp y := by
        apply Subtype.ext
        exact congrArg Subtype.val hclampy.symm
      rw [show f y = F (idx y) (point y) by rfl, hcompat', hpointy]
    have hix : idx x ≤ N := Nat.ceil_le.2 hxN.le
    have hcompatx := hcompat (idx x) N hix (point x)
    have hclampx : clamp x = ⟨x, by positivity, hxN.le⟩ := by
      apply Subtype.ext
      simp [clamp, min_eq_left hxN.le]
    have hpointx : dyadicHorizonInclusion hix (point x) = clamp x := by
      apply Subtype.ext
      exact congrArg Subtype.val hclampx.symm
    have hfx : f x = g x := by
      change F (idx x) (point x) = F N (clamp x)
      rw [hcompatx, hpointx]
    have hcontAt : Tendsto f (𝓝 x) (𝓝 (g x)) :=
      hg.continuousAt.congr' (Filter.EventuallyEq.symm hlocal)
    change Tendsto f (𝓝 x) (𝓝 (f x))
    simpa only [hfx] using hcontAt
  exact ⟨f, hcont, fun N x => hvalue N x⟩

/-- A path in the simultaneous good set has a continuous global extension from its dyadic values. -/
theorem exists_continuous_path_extension_on_goodSet {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ) {ω : Ω}
    (hω : ω ∈ goodSet X γ) :
    ∃ F : ℝ≥0 → ℝ, Continuous F ∧
      ∀ N (x : dyadicHorizonGrid N), F x.1.1 = X x.1.1 ω := by
  have hlocal : ∀ N : ℕ,
      ∃ FN : Set.Icc (0 : ℝ≥0) N → ℝ, Continuous FN ∧
        ∀ x : dyadicHorizonGrid N, FN x.1 = X x.1.1 ω := by
    intro N
    have hN : ω ∈ goodHorizonSet X N γ := by
      simpa [goodSet, Set.mem_iInter] using (Set.mem_iInter.mp hω N)
    change ω ∈ ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ k : ℕ,
      if n₀ ≤ n ∧ k < N * 2 ^ n then
        {ω | dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω) <
          dyadicIncrementThreshold γ n}
      else Set.univ at hN
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hN
    simp only [Set.mem_iInter] at hn₀
    apply exists_continuous_horizon_extension_of_increment_control hγ
      (f := fun t => X t ω) (N := N) (n₀ := n₀)
    intro n hn k hk
    have hstep := hn₀ n k
    have hstep' : dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω) <
        dyadicIncrementThreshold γ n := by
      simpa [hn, hk] using hstep
    exact le_of_lt hstep'
  let FN : ∀ N : ℕ, Set.Icc (0 : ℝ≥0) N → ℝ := fun N => Classical.choose (hlocal N)
  have hFN : ∀ N, Continuous (FN N) := fun N => (Classical.choose_spec (hlocal N)).1
  have hFNgrid : ∀ N (x : dyadicHorizonGrid N), FN N x.1 = X x.1.1 ω :=
    fun N => (Classical.choose_spec (hlocal N)).2
  have hcompat : ∀ N M (hNM : N ≤ M) x,
      FN N x = FN M (dyadicHorizonInclusion hNM x) := by
    intro N M hNM x
    exact continuous_horizon_extensions_compatible (f := fun t => X t ω)
      hNM (hFN N) (hFN M)
      (hFNgrid N) (hFNgrid M) x
  obtain ⟨F, hF, hFhorizon⟩ := exists_continuous_global_extension FN hFN hcompat
  refine ⟨F, hF, ?_⟩
  intro N x
  rw [hFhorizon N x.1]
  exact hFNgrid N x

end LISPowerLaw.Proofs.Brownian

end
