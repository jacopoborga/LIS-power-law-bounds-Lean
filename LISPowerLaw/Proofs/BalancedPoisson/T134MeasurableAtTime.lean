module

public import LISPowerLaw.Proofs.BalancedPoisson.T134Passage
public import Mathlib.MeasureTheory.Function.Piecewise

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A process with measurable fixed-time sections and right-continuous paths
is measurable when evaluated at a measurable finite random time. The proof
uses dyadic ceilings, which reduce each approximating evaluation to a
countable measurable partition. -/
theorem aemeasurable_process_at_measurable_time
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℝ≥0∞) (hS : Measurable S)
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (fun ω => X t ω) P)
    (hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    (hregular : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) :
    AEMeasurable (fun ω => X (S ω).toNNReal ω) P := by
  let k : ℕ → Ω → ℕ := fun j ω =>
    if S ω = ⊤ then 0 else Nat.ceil ((S ω).toNNReal * (2 : ℝ≥0) ^ j)
  let t : ℕ → ℕ → ℝ≥0 := fun j n => (n : ℝ≥0) / (2 : ℝ≥0) ^ j
  have hk : ∀ j, Measurable (k j) := by
    intro j
    have hto : Measurable (fun ω => (S ω).toNNReal) :=
      ENNReal.measurable_toNNReal.comp hS
    have hceil : Measurable (fun ω =>
        Nat.ceil ((S ω).toNNReal * (2 : ℝ≥0) ^ j)) := by
      exact Nat.measurable_ceil.comp
        (hto.mul (measurable_const : Measurable fun _ : Ω => (2 : ℝ≥0) ^ j))
    exact Measurable.ite (measurableSet_eq_fun hS measurable_const)
      measurable_const hceil
  have happrox : ∀ j, AEMeasurable (fun ω => X (t j (k j ω)) ω) P := by
    intro j
    let ι : Type := Set.range (k j)
    let fibers : ι → Set Ω := fun i => {ω | k j ω = i.val}
    have hs : IndexedPartition fibers := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ω i l hi hl
        exact Subtype.ext (hi.symm.trans hl)
      · intro i
        exact i.property.choose
      · intro i
        exact i.property.choose_spec
      · intro ω
        exact ⟨k j ω, ⟨ω, rfl⟩⟩
      · intro ω
        rfl
    have hm : ∀ i : ι, MeasurableSet (fibers i) := by
      intro i
      exact measurableSet_eq_fun (hk j) measurable_const
    have hf : ∀ i : ι, AEMeasurable (fun ω => X (t j i.val) ω) P := by
      intro i
      exact hX (t j i.val)
    have hpiece := hs.aemeasurable_piecewise hm hf
    have heq : hs.piecewise (fun i ω => X (t j i.val) ω) =
        fun ω => X (t j (k j ω)) ω := by
      funext ω
      change X (t j (hs.index ω).val) ω = X (t j (k j ω)) ω
      have hval : (hs.index ω).val = k j ω := by
        have hmem := hs.mem_index ω
        change k j ω = (hs.index ω).val at hmem
        exact hmem.symm
      rw [hval]
    rw [heq] at hpiece
    exact hpiece
  have hlimit : ∀ᵐ ω ∂P,
      Tendsto (fun j => X (t j (k j ω)) ω) atTop
        (𝓝 (X (S ω).toNNReal ω)) := by
    filter_upwards [hregular, hSfinite] with ω hω hfinite
    have hdyadic := tendsto_process_at_dyadicCeiling_of_ne_top
      (fun u => X u ω) (hω (S ω).toNNReal)
    simpa [k, t, hfinite] using hdyadic
  exact aemeasurable_of_tendsto_metrizable_ae atTop happrox hlimit

/-- An a.e. measurable real-valued count which is a natural number a.e. has a
measurable natural-valued representative with the same real value a.e. -/
theorem exists_measurable_nat_version_of_ae_natCast
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Ω → ℝ) (hC : AEMeasurable C P)
    (hnat : ∀ᵐ ω ∂P, ∃ n : ℕ, C ω = (n : ℝ)) :
    ∃ N : Ω → ℕ, Measurable N ∧ ∀ᵐ ω ∂P, (N ω : ℝ) = C ω := by
  let C' : Ω → ℝ := hC.mk C
  let N : Ω → ℕ := fun ω => Nat.floor (max (C' ω) 0)
  have hC'meas : Measurable C' := hC.measurable_mk
  have hNmeas : Measurable N := by
    exact Nat.measurable_floor.comp (hC'meas.max measurable_const)
  have hEq : C' =ᵐ[P] C := hC.ae_eq_mk.symm
  have hval : ∀ᵐ ω ∂P, (N ω : ℝ) = C ω := by
    filter_upwards [hEq, hnat] with ω hω ⟨n, hn⟩
    have hC' : C' ω = (n : ℝ) := hω.trans hn
    have hfloor : Nat.floor (max (C' ω) 0) = n := by
      rw [hC']
      simp
    change (Nat.floor (max (C' ω) 0) : ℝ) = C ω
    rw [hfloor, hn]
  exact ⟨N, hNmeas, hval⟩

end LISPowerLaw.Proofs.BalancedPoisson

end
