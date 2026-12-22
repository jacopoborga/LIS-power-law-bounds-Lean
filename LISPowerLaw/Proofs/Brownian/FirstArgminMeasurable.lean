module

public import Mathlib
public import LISPowerLaw.Frozen.D09_firstArgmin

/-! Provider of `LISPowerLaw.Gates.gate_measurable_firstArgmin` (frozen in `LISPowerLaw/Frozen/T199_gate_measurable_firstArgmin.lean`). Proof work goes here; this module must
never import the frozen anchor.

Plan: `firstArgmin f ≤ a ↔ ∀ u, ∃ s ≤ a, f s ≤ f u`; the right side is an intersection over `u` of
closed sets (projection of a closed set along the compact factor `Iic a`), so it is closed,
hence Borel; conclude with `measurable_of_Iic`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Brownian

open LISPowerLaw

private lemma isCompact_Iic_I (a : I) : IsCompact (Set.Iic a : Set I) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

private lemma firstArgmin_le_iff (f : C(I, ℝ)) (a : I) :
    firstArgmin f ≤ a ↔ ∀ u : I, ∃ s : I, s ≤ a ∧ f s ≤ f u := by
  have hS : IsClosed {s : I | ∀ u : I, f s ≤ f u} := by
    have : {s : I | ∀ u : I, f s ≤ f u} = ⋂ u : I, {s : I | f s ≤ f u} := by
      ext s; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_le f.continuous continuous_const
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := I)) f.continuous.continuousOn
  have hne : {s : I | ∀ u : I, f s ≤ f u}.Nonempty := ⟨m, fun u => hm (Set.mem_univ u)⟩
  constructor
  · intro h u
    exact ⟨firstArgmin f, h, hS.csInf_mem hne (OrderBot.bddBelow _) u⟩
  · intro h
    obtain ⟨s0, hs0, hmin⟩ := (isCompact_Iic_I a).exists_isMinOn
      (Set.nonempty_Iic (a := a)) f.continuous.continuousOn
    have hs : s0 ∈ {s : I | ∀ u : I, f s ≤ f u} := by
      intro u
      obtain ⟨s, hsa, hsu⟩ := h u
      exact (hmin hsa).trans hsu
    exact (csInf_le (OrderBot.bddBelow _) hs).trans hs0

private lemma isClosed_aux (a u : I) :
    IsClosed {f : C(I, ℝ) | ∃ s : I, s ≤ a ∧ f s ≤ f u} := by
  have : CompactSpace (Set.Iic a) := isCompact_iff_compactSpace.mp (isCompact_Iic_I a)
  have hc : IsClosed {p : C(I, ℝ) × Set.Iic a | p.1 (p.2 : I) ≤ p.1 u} := by
    refine isClosed_le ?_ ?_
    · exact continuous_eval.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    · exact continuous_eval.comp (continuous_fst.prodMk continuous_const)
  have := isClosedMap_fst_of_compactSpace (X := C(I, ℝ)) (Y := Set.Iic a) _ hc
  convert this using 1
  ext f
  simp

theorem measurable_firstArgmin : Measurable (firstArgmin : C(I, ℝ) → I) := by
  refine measurable_of_Iic fun a => ?_
  have : (firstArgmin : C(I, ℝ) → I) ⁻¹' Set.Iic a =
      ⋂ u : I, {f : C(I, ℝ) | ∃ s : I, s ≤ a ∧ f s ≤ f u} := by
    ext f
    simpa using firstArgmin_le_iff f a
  rw [this]
  exact (isClosed_iInter fun u => isClosed_aux a u).measurableSet

end LISPowerLaw.Brownian
