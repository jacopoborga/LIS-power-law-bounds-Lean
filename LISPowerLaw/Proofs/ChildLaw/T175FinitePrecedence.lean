module

public import Mathlib
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- T161's almost-sure precedence characterization holds simultaneously for every distinct
pair in a finite block of iid sample tags. -/
theorem ae_excPrec_iff_excPsi_lt_finPairs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
      (ExcPrec (e ω) (s ω) (V i.val ω) (V j.val ω) ↔
        excPsi (e ω) (s ω) (V i.val ω) < excPsi (e ω) (s ω) (V j.val ω)) := by
  have hT161 := LISPowerLaw.Proofs.GateLemmas.excPrec_iff_excPsi_lt
    p hp0 hp1 P e s V he_meas he hs hes hV hVind
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · filter_upwards [] with ω
    intro hne
    exact (hne hij).elim
  · have hpair := hT161 i.val j.val (by
      intro hval
      exact hij (Fin.ext hval))
    filter_upwards [hpair] with ω hω
    intro _
    exact hω

/-- Independence of the excursion and sign data from the sample sequence follows by projecting
the distinguished split tag out of the triple used in the T175 hypotheses. -/
theorem indep_pathSigns_samples_of_indep_splitAndSamples {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (V : ℕ → Ω → I)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω))
      (fun ω i => V i ω) P) :
    IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P := by
  have hproj : Measurable
      (fun z : (I → ℝ) × ((ℕ → Sign) × I) => (z.1, z.2.1)) := by
    fun_prop
  have hcomp := IndepFun.comp hTV hproj measurable_id
  change IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
    (fun ω i => V i ω) P at hcomp
  exact hcomp

/-- The T175 triple-independence hypothesis supplies T161's simultaneous precedence
equivalences for every distinct pair in the finite sample block. -/
theorem ae_T175_parentPrecedence_finPairs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω))
      (fun ω i => V i ω) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
      (ExcPrec (e ω) (s ω) (V i.val ω) (V j.val ω) ↔
        excPsi (e ω) (s ω) (V i.val ω) < excPsi (e ω) (s ω) (V j.val ω)) := by
  exact ae_excPrec_iff_excPsi_lt_finPairs p hp0 hp1 e s V he_meas he hs hes hV
    (indep_pathSigns_samples_of_indep_splitAndSamples e s T V hTV)
end LISPowerLaw.Proofs.ChildLaw

end
