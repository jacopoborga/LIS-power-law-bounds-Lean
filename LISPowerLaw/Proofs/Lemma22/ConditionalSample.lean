module

public import LISPowerLaw.Proofs.Setup.CondIID
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.Lemma22

open LISPowerLaw
open LISPowerLaw.Setup

/-- For measurable excursion, signs, and uniform sequence data, the separable-permuton map gives
the conditional-iid sample required in Lemma 2.2. -/
theorem conditionalSample_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he : Measurable e) (hs : Measurable s)
    (hU : Measurable (fun ω i => U i ω))
    (hULaw : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hInd : (fun ω => (e ω, s ω)) ⟂ᵢ[P] (fun ω i => U i ω)) :
    ∃ (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I),
      Measurable[_, borel (ProbabilityMeasure (I × I))] M ∧
      (∀ ω, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω)) ∧
      (∀ i, Measurable (Z i)) ∧
      (∀ i, Z i = fun ω => (U i ω, excPsi (e ω) (s ω) (U i ω))) ∧
      IsCondIIDSample P M Z := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  have hX : Measurable X := he.prodMk hs
  let G : (C(I, ℝ) × (ℕ → Sign)) → I → I × I :=
    fun y t => (t, excPsi y.1 y.2 t)
  have hG : Measurable (Function.uncurry G) :=
    measurable_snd.prodMk measurable_excPsi_joint
  let M : Ω → ProbabilityMeasure (I × I) := fun ω => sepPermutonPM (X ω)
  have hM : Measurable[_, borel (ProbabilityMeasure (I × I))] M :=
    measurable_sepPermutonPM.comp hX
  have hM_eq : ∀ ω, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω) := by
    intro ω
    rfl
  have hMhat : ∀ y : C(I, ℝ) × (ℕ → Sign),
      (sepPermutonPM y : Measure (I × I)) =
        (volume : Measure I).map (G y) := by
    intro y
    rfl
  let Z : ℕ → Ω → I × I := fun i ω => G (X ω) (U i ω)
  have hZ : ∀ i, Measurable (Z i) := by
    intro i
    have hUi : Measurable (U i) := (measurable_pi_apply i).comp hU
    exact hG.comp (hX.prodMk hUi)
  have hcond : IsCondIIDSample P M Z := by
    have hUi : ∀ i, Measurable (U i) := fun i => (measurable_pi_apply i).comp hU
    exact LISPowerLaw.Setup.condIID_core hX hUi hULaw hInd hG
      measurable_sepPermutonPM hMhat
  refine ⟨M, Z, hM, hM_eq, hZ, ?_, hcond⟩
  intro i
  funext ω
  rfl

end LISPowerLaw.Proofs.Lemma22

end
