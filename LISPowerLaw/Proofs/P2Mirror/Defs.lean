module

public import Mathlib

@[expose] public section

/-! # Mirrors of four package-2 (r6) definitions

Package 2 (definition draft, SHA-256 `898c4ff3…`) awaits the author's approval. These four
definitions copy its bodies byte for byte under other names, so that infrastructure packets can
state lemmas now; after the freeze, each mirror is bridged to its frozen definition by `rfl` /
`Iff.rfl` (INT provider design §3). This file is never edited. -/

namespace LISPowerLaw.Proofs.P2Mirror

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Body of package-2 r6 `IsPoissonRandomMeasure` (bridge after the freeze: `Iff.rfl`). -/
def IsLaplacePRM {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (N : Ω → Measure α) (P : Measure Ω) (μ : Measure α) [SigmaFinite μ] : Prop :=
  IsProbabilityMeasure P ∧
    ∀ f : α → ℝ, Measurable f → (∀ x, 0 ≤ f x) → Integrable f μ →
      (∀ᵐ ω ∂P, Integrable f (N ω)) ∧
      AEMeasurable (fun ω => Real.exp (-∫ x, f x ∂N ω)) P ∧
      ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P =
        Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ)

/-- Body of package-2 r6 `IsSubordinatorWithLevyMeasure` (bridge after the freeze: `Iff.rfl`). -/
def IsSubordinatorLM {Ω : Type*} [MeasurableSpace Ω]
    (X : NNReal → Ω → ℝ) (P : Measure Ω) (ν : Measure (Set.Ioi (0 : ℝ))) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone (fun t : NNReal => X t ω) ∧
      ∀ t : NNReal, ContinuousWithinAt (fun s : NNReal => X s ω) (Set.Ici t) t) ∧
    (∀ s t : NNReal, HasLaw (fun ω => X (s + t) ω - X s ω) (P.map (X t)) P) ∧
    (∀ (n : ℕ) (s t : Fin n → NNReal), (∀ i, s i ≤ t i) →
      (∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) →
      iIndepFun (fun i ω => X (t i) ω - X (s i) ω) P) ∧
    ∀ t : NNReal, ∀ q : ℝ, 0 ≤ q →
      Integrable (fun ω => Real.exp (-q * X t ω)) P ∧
        Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))) ν ∧
        ∫ ω, Real.exp (-q * X t ω) ∂P =
          Real.exp (-(t : ℝ) * ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂ν)

/-- Body of package-2 r6 `HasStatIndepIncrements` (bridge after the freeze: `Iff.rfl`). -/
def HasStatIndepIncrementsM {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E]
    (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  (∀ s t : ℝ≥0, HasLaw (fun ω => X (s + t) ω - X s ω) (P.map (X t)) P) ∧
    ∀ (n : ℕ) (s t : Fin n → ℝ≥0), (∀ i, s i ≤ t i) →
      (∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) →
      iIndepFun (fun i ω => X (t i) ω - X (s i) ω) P

/-- Body of package-2 r6 `lebesgueNNReal` (bridge after the freeze: `rfl`). -/
noncomputable def lebesgueNNRealM : Measure ℝ≥0 := (volume : Measure ℝ).comap NNReal.toReal
instance lebesgueNNRealM_sigmaFinite : SigmaFinite lebesgueNNRealM := .comap _ measurable_coe_nnreal_real.nullMeasurable

end LISPowerLaw.Proofs.P2Mirror
