module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.StoppingStrata
public import LISPowerLaw.Proofs.StrongBranching.PastCellEndpoints

/-! Measurability of dyadic stopping strata restricted to the finite hAJ event. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- At every dyadic grid height, the stopping stratum on which the live tags have the prescribed
finite partition is measurable with respect to the branching past at that height. -/
theorem measurableSet_finiteDyadic_hAJStratum
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (n m : ℕ)
    (J : Finset (Fin k)) (π : Fin k → Fin k)
    (hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal))
    (hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        (A ∩ {ω | τ ω ≤ (h : EReal)})) :
    MeasurableSet[branchingPast e s U
      ⟨(m : ℝ) / (2 : ℝ) ^ n,
        div_nonneg (by exact_mod_cast (Nat.zero_le m))
          (le_of_lt (pow_pos (by norm_num) _))⟩]
      (A ∩ {ω | dyadicCeiling ((τ ω).toReal) n =
        (m : ℝ) / (2 : ℝ) ^ n} ∩
        {ω | (∀ i : Fin k,
          (i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
            ((m : ℝ) / (2 : ℝ) ^ n))) ∧
          ∀ i ∈ J, ∀ j ∈ J,
            (U j ω ∈ taggedCell (e ω) (U i ω) ((m : ℝ) / (2 : ℝ) ^ n) ↔
              π i = π j)}) := by
  have hqnonneg : 0 ≤ (m : ℚ) / (2 : ℚ) ^ n := by positivity
  let q : Set.Ici (0 : ℚ) := ⟨(m : ℚ) / (2 : ℚ) ^ n, hqnonneg⟩
  have hq : ((q : ℚ) : ℝ) = (m : ℝ) / (2 : ℝ) ^ n := by
    simp [q, Rat.cast_div, Rat.cast_pow]
  have hstratum := measurableSet_finiteDyadicCeilingStratum e s U τ A n m
    hfinite hnonneg hAτ
  have hgood := measurableSet_dyadic_hAJ_event e s U
    ((m : ℝ) / (2 : ℝ) ^ n)
    (div_nonneg (by exact_mod_cast (Nat.zero_le m))
      (le_of_lt (pow_pos (by norm_num) _))) q hq J π
  exact hstratum.inter hgood

end LISPowerLaw.Proofs.StrongBranching

end
