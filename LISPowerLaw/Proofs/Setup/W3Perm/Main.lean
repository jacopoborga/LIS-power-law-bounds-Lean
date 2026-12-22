module

public import LISPowerLaw.Proofs.Setup.W3Perm.Pit
public import LISPowerLaw.Proofs.Setup.W3Perm.Conc1

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Setup.W3Perm

open LISPowerLaw

theorem ae_wf (f : I → ℝ)
    (hreg : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧ ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u) :
    ∀ᵐ x : I ∂(volume : Measure I), ∀ᵐ y : I ∂(volume : Measure I), Wf f x y := by
  have h1 := Measure.ae_ae_of_ae_prod (μ := (volume : Measure I)) (ν := (volume : Measure I)) hreg
  have h2' : ∀ᵐ q : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      q.2 < q.1 → ∃ m : I, q.2 < m ∧ m < q.1 ∧ ∀ u : I, q.2 ≤ u → u ≤ q.1 → u ≠ m → f m < f u :=
    (Measure.measurePreserving_swap (μ := (volume : Measure I)) (ν := (volume : Measure I))).quasiMeasurePreserving.ae hreg
  have h2 := Measure.ae_ae_of_ae_prod h2'
  filter_upwards [h1, h2] with x hx hx2
  have hne := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure I)) x)
  filter_upwards [hx, hx2, hne] with y a b c
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl ⟨h, a h⟩
  · exact absurd h.symm c
  · exact Or.inr ⟨h, b h⟩

theorem isPermuton_sepPermuton_of_ae_regular (f : I → ℝ) (s : ℕ → Sign)
    (hreg : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧ ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → f m < f u) :
    IsPermuton (sepPermuton f s) := by
  have hg : Measurable fun t : I => (t, excPsi f s t) := measurable_id.prodMk (measurable_excPsi f s)
  have hgood : GoodRel (volume : Measure I) (ExcPrec f s) (Wf f) :=
    { meas := measurableSet_excPrec f s
      ae := ae_wf f hreg
      symm := fun _ _ h => Wf.symm h
      anti := fun _ _ h => Wf.anti h
      trans := fun _ _ _ h1 h2 h3 e1 e2 => Wf.trans_aux h1 h2 h3 e1 e2 }
  have hsnd : (volume : Measure I).map (excPsi f s) = volume := by
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply (measurable_excPsi f s) measurableSet_Iic, unitInterval.volume_Iic]
    have := hgood.psi_cdf (a : ℝ) a.2.1 a.2.2
    rw [← this]
    congr 1
  refine ⟨?_, ?_, ?_⟩
  · unfold sepPermuton
    exact ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  · unfold sepPermuton
    rw [Measure.map_map measurable_fst hg]
    exact Measure.map_id
  · unfold sepPermuton
    rw [Measure.map_map measurable_snd hg]
    exact hsnd
