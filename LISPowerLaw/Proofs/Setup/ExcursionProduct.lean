module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.T34_exists_brownianExcursion
public import LISPowerLaw.Proofs.Setup.ProductIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

set_option linter.style.haveILetI false

namespace LISPowerLaw.Setup

theorem exists_signedExcursionProduct (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : Ω → C(I, ℝ))
      (s : Ω → ℕ → Sign) (U : ℕ → Ω → I),
      IsProbabilityMeasure P ∧ (∀ t : I, Measurable fun ω => e ω t) ∧ IsBrownianExcursion e P ∧
      HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P ∧
      Measurable s ∧
      HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
      Measurable (fun ω i => U i ω) ∧
      IndepFun (fun ω t => e ω t) s P ∧
      IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P ∧
      IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P := by
  obtain ⟨Ωe, mΩe, Pe, e₀, hPe, he₀, hExc⟩ := LISPowerLaw.exists_brownianExcursion
  letI : MeasurableSpace Ωe := mΩe
  letI : IsProbabilityMeasure Pe := hPe
  let Signs := ℕ → Sign
  let Units := ℕ → I
  let μs : Measure Signs := Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p
  let μu : Measure Units := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  let Ω := (Ωe × Signs) × Units
  let P : Measure Ω := (Pe.prod μs).prod μu
  let e : Ω → C(I, ℝ) := fun ω => e₀ ω.1.1
  let s : Ω → Signs := fun ω => ω.1.2
  let U : ℕ → Ω → I := fun i ω => ω.2 i
  letI : IsProbabilityMeasure μs := by infer_instance
  letI : IsProbabilityMeasure μu := by infer_instance
  letI : IsProbabilityMeasure (Pe.prod μs) := by infer_instance
  letI : IsProbabilityMeasure P := by infer_instance
  have he : ∀ t : I, Measurable fun ω : Ω => e ω t := by
    intro t
    exact (he₀ t).comp (measurable_fst.comp measurable_fst)
  have hE₀ : Measurable fun ω : Ωe => (fun t : I => e₀ ω t) := measurable_pi_iff.mpr he₀
  have hE₀C : Measurable (e₀ : Ωe → C(I, ℝ)) := ContinuousMap.measurable_iff_eval.mpr he₀
  have hE : Measurable fun ω : Ω => (fun t : I => e ω t) := measurable_pi_iff.mpr he
  have hS : Measurable (s : Ω → Signs) := by
    dsimp [s]
    fun_prop
  have hU : Measurable fun ω : Ω => (fun i : ℕ => U i ω) := by
    change Measurable (fun ω : Ω => ω.2)
    exact measurable_snd
  have hBrown : IsBrownianExcursion e P := by
    rcases hExc with ⟨Ω', mΩ', P', W, hW, hPe', hP', hWb, heA, hvA, hLaw⟩
    letI : MeasurableSpace Ω' := mΩ'
    letI : IsProbabilityMeasure P' := hP'
    refine ⟨Ω', mΩ', P', W, hW, inferInstance, hP', hWb, ?_, hvA, ?_⟩
    · exact hE.aemeasurable
    · have hproj : P.map (Prod.fst ∘ Prod.fst) = Pe := by
        dsimp [P]
        change Measure.map (Prod.fst ∘ Prod.fst) ((Pe.prod μs).prod μu) = Pe
        rw [← Measure.map_map measurable_fst measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul,
          Measure.map_fst_prod, measure_univ, one_smul]
      change P.map ((fun ω : Ωe => (fun t : I => e₀ ω t)) ∘
        (Prod.fst ∘ Prod.fst)) = _
      rw [← Measure.map_map hE₀ (measurable_fst.comp measurable_fst), hproj, hLaw]
  have hsLaw : HasLaw s μs P := by
    refine ⟨hS.aemeasurable, ?_⟩
    change P.map (Prod.snd ∘ Prod.fst) = μs
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hULaw : HasLaw (fun ω i => U i ω) μu P := by
    refine ⟨hU.aemeasurable, ?_⟩
    change P.map Prod.snd = μu
    dsimp [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hIndES : (fun ω : Ω => (fun t : I => e ω t)) ⟂ᵢ[P] s := by
    have hinner : (fun a : Ωe × Signs => (fun t : I => e₀ a.1 t)) ⟂ᵢ[Pe.prod μs]
        (fun a => a.2) := by
      exact indepFun_prod (X := fun a : Ωe => (fun t : I => e₀ a t))
        (Y := fun a : Signs => a) hE₀ measurable_id
    exact LISPowerLaw.Setup.indepFun_comp_fst_prod hinner
  have hES : Measurable fun ω : (Ωe × Signs) =>
      ((fun t : I => e₀ ω.1 t), ω.2) := (hE₀.comp measurable_fst).prodMk measurable_snd
  have hIndEU : (fun ω : Ω => ((fun t : I => e ω t), s ω)) ⟂ᵢ[P]
      (fun ω i => U i ω) := indepFun_prod hES measurable_id
  have hESC : Measurable fun a : Ωe × Signs => (e₀ a.1, a.2) :=
    (hE₀C.comp measurable_fst).prodMk measurable_snd
  have hIndECU : (fun ω : Ω => (e ω, s ω)) ⟂ᵢ[P]
      (fun ω i => U i ω) := indepFun_prod hESC measurable_id
  exact ⟨Ω, inferInstance, P, e, s, U, inferInstance, he, hBrown, hsLaw, hS, hULaw, hU,
    hIndES, hIndEU, hIndECU⟩

end LISPowerLaw.Setup

end
