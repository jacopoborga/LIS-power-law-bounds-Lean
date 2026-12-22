module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Probability.Process.Kolmogorov
public import LISPowerLaw.Proofs.Brownian.KCGrid
public import LISPowerLaw.Proofs.Brownian.KCExtension

@[expose] public section

open MeasureTheory Filter Topology
open ProbabilityTheory
open scoped NNReal

namespace LISPowerLaw.Proofs.Brownian

/-- A pointwise limit on a measurable good set, extended by zero, is measurable. -/
theorem measurable_ite_of_tendsto_on_measurable_set {Ω : Type*} [MeasurableSpace Ω]
    {G : Set Ω} [DecidablePred (fun ω : Ω => ω ∈ G)] (hG : MeasurableSet G)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ ω ∈ G, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Measurable (fun ω => if ω ∈ G then g ω else 0) := by
  have hseq : ∀ n, Measurable (fun ω => if ω ∈ G then f n ω else 0) := by
    intro n
    exact Measurable.ite hG (hf n) measurable_const
  have hconv_pointwise : ∀ ω,
      Tendsto (fun n => if ω ∈ G then f n ω else 0) atTop
        (𝓝 (if ω ∈ G then g ω else 0)) := by
    intro ω
    by_cases hω : ω ∈ G
    · simpa [hω] using hlim ω hω
    · simp [hω]
  have hconv : Tendsto (fun n ω => if ω ∈ G then f n ω else 0) atTop
      (𝓝 fun ω => if ω ∈ G then g ω else 0) := tendsto_pi_nhds.2 hconv_pointwise
  exact measurable_of_tendsto_metrizable hseq hconv

/-- A fixed dyadic approximation sequence gives measurable extension values on a good set. -/
theorem measurable_ite_of_dyadic_path_limit {Ω : Type*} [MeasurableSpace Ω]
    {G : Set Ω} [DecidablePred (fun ω : Ω => ω ∈ G)] (hG : MeasurableSet G)
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (d : ℕ → ℝ≥0) {g : Ω → ℝ}
    (hlim : ∀ ω ∈ G, Tendsto (fun n => X (d n) ω) atTop (𝓝 (g ω))) :
    Measurable (fun ω => if ω ∈ G then g ω else 0) := by
  exact measurable_ite_of_tendsto_on_measurable_set hG
    (fun n => hX.measurable (d n)) hlim

/-- The globally glued good path is continuous for every sample point. -/
theorem goodPathExtensionExists {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (ω : Ω) :
    ∃ F : ℝ≥0 → ℝ, Continuous F ∧
      (ω ∈ goodSet X γ → ∀ N (x : dyadicHorizonGrid N), F x.1.1 = X x.1.1 ω) := by
  classical
  by_cases hω : ω ∈ goodSet X γ
  · obtain ⟨F, hF, hgrid⟩ :=
      exists_continuous_path_extension_on_goodSet (X := X) hγ hω
    exact ⟨F, hF, fun _ => hgrid⟩
  · exact ⟨0, continuous_const, fun h => (hω h).elim⟩

noncomputable def goodPathExtension {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (ω : Ω) : ℝ≥0 → ℝ :=
  Classical.choose (goodPathExtensionExists (X := X) hγ ω)

noncomputable def gluedGoodPath {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (ω : Ω) : ℝ≥0 → ℝ := by
  classical
  exact if hω : ω ∈ goodSet X γ then
    goodPathExtension (X := X) hγ ω
  else 0

/-- Every glued path is continuous, on and off the good set. -/
theorem continuous_gluedGoodPath {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (ω : Ω) : Continuous (gluedGoodPath (X := X) hγ ω) := by
  classical
  by_cases hω : ω ∈ goodSet X γ
  · simp [gluedGoodPath, hω]
    exact (Classical.choose_spec (goodPathExtensionExists (X := X) hγ ω)).1
  · simp [gluedGoodPath, hω]
    exact (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))

/-- Coordinate measurability of the chosen path on the good set, extended by zero. -/
theorem measurable_gluedGoodPath_at {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0} {γ : ℝ}
    (hX : IsKolmogorovProcess X P p q M) (hγ : 0 < γ) (t : ℝ≥0) :
    Measurable (fun ω => gluedGoodPath (X := X) (γ := γ) hγ ω t) := by
  classical
  have hG : MeasurableSet (goodSet X γ) := measurableSet_goodSet hX γ
  let N : ℕ := ⌈t⌉₊
  have htN : t ≤ (N : ℝ≥0) := by
    dsimp [N]
    exact Nat.le_ceil t
  let tN : Set.Icc (0 : ℝ≥0) N := ⟨t, by positivity, htN⟩
  obtain ⟨d, _hrate, hconv⟩ := exists_dyadicHorizonGrid_seq_tendsto N tN
  have hcoord : Tendsto (fun n => (d n).1.1) atTop (𝓝 t) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hconv
  let g : Ω → ℝ := fun ω => gluedGoodPath (X := X) hγ ω t
  have hlim : ∀ ω ∈ goodSet X γ,
      Tendsto (fun n => X (d n).1.1 ω) atTop (𝓝 (g ω)) := by
    intro ω hω
    let F : ℝ≥0 → ℝ := goodPathExtension (X := X) hγ ω
    have hFcont : Continuous F := by
      exact (Classical.choose_spec (goodPathExtensionExists (X := X) hγ ω)).1
    have hFgrid : ∀ N (x : dyadicHorizonGrid N),
        F x.1.1 = X x.1.1 ω := by
      intro N x
      exact (Classical.choose_spec (goodPathExtensionExists (X := X) hγ ω)).2 hω N x
    have hseq : Tendsto (fun n => F ((d n).1 : ℝ≥0)) atTop (𝓝 (F t)) :=
      hFcont.continuousAt.tendsto.comp hcoord
    have heq (n : ℕ) : F ((d n).1 : ℝ≥0) = X (d n).1.1 ω := by
      exact hFgrid N (d n)
    have htarget : F t = g ω := by
      change F t = (if h : ω ∈ goodSet X γ then goodPathExtension (X := X) hγ ω else 0) t
      rw [dite_eq_left hω]
    rw [← htarget]
    apply hseq.congr'
    filter_upwards [] with n
    exact heq n
  have hmeas := measurable_ite_of_dyadic_path_limit hG hX
    (fun n => (d n).1.1) hlim
  convert hmeas using 1
  funext ω
  by_cases hω : ω ∈ goodSet X γ <;> simp [gluedGoodPath, hω, g]

end LISPowerLaw.Proofs.Brownian

end
