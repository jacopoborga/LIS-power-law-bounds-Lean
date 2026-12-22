module

public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.ExcursionRegularity.Density
public import LISPowerLaw.Proofs.ExcursionRegularity.LevelSets
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity
public import LISPowerLaw.Proofs.ExcursionRegularity.Split
public import LISPowerLaw.Proofs.ExcursionRegularity.VervaatNoEqualSplit

/-! Shared almost-sure path properties used by the lower-bound cell gates.

Proof route: combine the landed source-derived regularity results once, then use the bundle in the
pathwise arguments. T162 uses strict distinct minima and `HasNoEqualSplit`; T165 uses strict
distinct minima alongside the sampled-point regularity results from Lemma22; T168 uses dense
local minima, positivity, and endpoint zeros; T172 uses strict minima and nullity of their level
sets. T169 and T171 additionally wait for their specified CMS exports. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Almost every excursion path has the regularity properties needed for the pathwise
lower-bound cell arguments. -/
theorem ae_regularPathBundle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P,
      Regularity.HasStrictDistinctInteriorLocalMinima (e ω) ∧
      ExcursionRegularity.HasNoEqualSplit (e ω) ∧
      Dense {m : I | IsLocalMin (fun t : I => e ω t) m} ∧
      (∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < e ω t) ∧
      e ω 0 = 0 ∧ e ω 1 = 0 ∧
      (∀ m : I, IsLocalMin (fun t : I => e ω t) m →
        volume {t : I | e ω t = e ω m} = 0) := by
  filter_upwards
    [Regularity.ae_localMin_strict_distinct he_meas he,
      ExcursionRegularity.ae_no_equal_split e he_meas he,
      ExcursionRegularity.ae_dense_localMin e he_meas he,
      ExcursionRegularity.ae_pos_interior e he_meas he,
      ExcursionRegularity.ae_excursion_endpoints_zero e he,
      ExcursionRegularity.ae_volume_levelSet_localMin e he_meas he]
    with ω hstrict hsplit hdense hpos hend hlevel
  exact ⟨hstrict, hsplit, hdense, hpos, hend.1, hend.2, hlevel⟩

end LISPowerLaw.Proofs.LowerBoundCells

end
