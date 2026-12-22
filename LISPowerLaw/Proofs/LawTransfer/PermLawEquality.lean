module

public import LISPowerLaw.Proofs.LawTransfer.ExcursionLaw
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton
public import LISPowerLaw.Proofs.Regularity.Measurability

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace LISPowerLaw.Proofs.LawTransfer

open LISPowerLaw

/-- The induced permutation has the same law in two conditional-iid excursion/permuton
constructions with the same sign parameter. -/
theorem perm_law_eq (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ =>
      bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (_hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (_hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (M' : Ω' → ProbabilityMeasure (I × I))
    (Z' : ℕ → Ω' → I × I)
    (he'_meas : ∀ t : I, Measurable fun ω => e' ω t) (he' : IsBrownianExcursion e' P')
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ =>
      bernoulliMeasure Sign.plus Sign.minus p) P')
    (hes' : IndepFun (fun ω t => e' ω t) s' P')
    (_hM'_meas : Measurable[_, borel _] M')
    (hM' : ∀ᵐ ω' ∂P', (M' ω' : Measure (I × I)) = sepPermuton (e' ω') (s' ω'))
    (_hZ'_meas : ∀ i, Measurable (Z' i)) (hZ' : IsCondIIDSample P' M' Z')
    (n : ℕ) (A : Set (Equiv.Perm (Fin n))) :
    P {ω | inducedPerm (fun i : Fin n => Z i ω) ∈ A} =
      P' {ω | inducedPerm (fun i : Fin n => Z' i ω) ∈ A} := by
  have heC : Measurable e := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he_meas
  have heC' : Measurable e' := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he'_meas
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let X' : Ω' → C(I, ℝ) × (ℕ → Sign) := fun ω' => (e' ω', s' ω')
  have hX : AEMeasurable X P := (heC.aemeasurable.prodMk hs.aemeasurable)
  have hX' : AEMeasurable X' P' := (heC'.aemeasurable.prodMk hs'.aemeasurable)
  have hLaw := excursionSign_law_eq e s e' s' he he' hs hs' hes hes'
  have hMlaw := sepPermutonPM_law_eq_of_ae_underlying_eq X X' M M' hX hX'
    (by simpa [Setup.sepPermutonPM, X] using hM)
    (by simpa [Setup.sepPermutonPM, X'] using hM') hLaw
  have hMAE : AEMeasurable M P := by
    have hsep : AEMeasurable (fun ω => Setup.sepPermutonPM (X ω)) P :=
      measurable_sepPermutonPM_giry.comp_aemeasurable hX
    have hEq : M =ᵐ[P] fun ω => Setup.sepPermutonPM (X ω) := by
      filter_upwards [hM] with ω hω
      exact Subtype.ext (by simpa [Setup.sepPermutonPM, X] using hω)
    exact hsep.congr hEq.symm
  have hM'AE : AEMeasurable M' P' := by
    have hsep : AEMeasurable (fun ω' => Setup.sepPermutonPM (X' ω')) P' :=
      measurable_sepPermutonPM_giry.comp_aemeasurable hX'
    have hEq : M' =ᵐ[P'] fun ω' => Setup.sepPermutonPM (X' ω') := by
      filter_upwards [hM'] with ω' hω'
      exact Subtype.ext (by simpa [Setup.sepPermutonPM, X'] using hω')
    exact hsep.congr hEq.symm
  exact condIID_inducedPerm_event_eq_of_parameter_law_eq M Z hZ hMAE
    M' Z' hZ' hM'AE n A hMlaw

end LISPowerLaw.Proofs.LawTransfer

end
