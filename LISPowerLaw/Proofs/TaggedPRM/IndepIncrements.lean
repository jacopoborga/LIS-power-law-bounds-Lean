module

public import Mathlib
public import LISPowerLaw.Frozen.D86_HasStatIndepIncrements

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- TP3: `HasStatIndepIncrements` only depends on each `X t` up to a null set. -/
theorem hasStatIndepIncrements_congr {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddGroup E] {P : Measure Ω} {X Y : ℝ≥0 → Ω → E} (h : ∀ t, X t =ᵐ[P] Y t) :
    HasStatIndepIncrements X P ↔ HasStatIndepIncrements Y P := by
  change
    ((∀ s t : ℝ≥0, HasLaw (fun ω => X (s + t) ω - X s ω) (P.map (X t)) P) ∧
      ∀ (n : ℕ) (s t : Fin n → ℝ≥0), (∀ i, s i ≤ t i) →
        (∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) →
        iIndepFun (fun i ω => X (t i) ω - X (s i) ω) P) ↔ _
  constructor
  · rintro ⟨hlaw, hind⟩
    refine ⟨?_, ?_⟩
    · intro s t
      have hmap : P.map (X t) = P.map (Y t) := Measure.map_congr (h t)
      have hlaw' : HasLaw (fun ω => X (s + t) ω - X s ω) (P.map (Y t)) P := by
        rw [← hmap]
        exact hlaw s t
      exact (hasLaw_congr (Filter.EventuallyEq.sub (h (s + t)) (h s))).mp hlaw'
    · intro n s t hst hdisj
      exact iIndepFun.congr
        (fun i => Filter.EventuallyEq.sub (h (t i)) (h (s i)))
        (hind n s t hst hdisj)
  · rintro ⟨hlaw, hind⟩
    refine ⟨?_, ?_⟩
    · intro s t
      have hmap : P.map (X t) = P.map (Y t) := Measure.map_congr (h t)
      have hlaw' : HasLaw (fun ω => Y (s + t) ω - Y s ω) (P.map (X t)) P := by
        rw [hmap]
        exact hlaw s t
      exact (hasLaw_congr (Filter.EventuallyEq.sub (h (s + t)) (h s))).mpr hlaw'
    · intro n s t hst hdisj
      exact iIndepFun.congr
        (fun i => (Filter.EventuallyEq.sub (h (t i)) (h (s i))).symm)
        (hind n s t hst hdisj)

end LISPowerLaw.Proofs.TaggedPRM

end
