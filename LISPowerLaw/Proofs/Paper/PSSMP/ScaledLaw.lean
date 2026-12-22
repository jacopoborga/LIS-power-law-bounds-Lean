module

public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.CellMeasurability.Lengths
public import LISPowerLaw.Proofs.TagBranching.PastRecovery
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyRegularity
public import LISPowerLaw.Proofs.TaggedLaw.TL4DataCore

/-! Decode the tagged excursion before evaluating at the rescaled height. This gives
joint measurability in the initial mass and the sample, including at mass zero.
Push forward the raw excursion/tag law, then compose rescalings to prove self-similarity. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.PSSMP

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TagBranching
open scoped unitInterval ENNReal NNReal

noncomputable section

def height (x s : ℝ≥0) : ℝ := (s : ℝ) / Real.sqrt x

theorem height_nonneg (x s : ℝ≥0) : 0 ≤ height x s :=
  div_nonneg s.coe_nonneg (Real.sqrt_nonneg _)

theorem height_mono (x : ℝ≥0) : Monotone (height x) :=
  fun _ _ h => div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr h) (Real.sqrt_nonneg _)

theorem height_add (x s t : ℝ≥0) : height x (s + t) = height x s + height x t := by
  rw [height, NNReal.coe_add, add_div]
  rfl

def scaled (x : ℝ≥0) (z : ChildSpace) (s : ℝ≥0) : ℝ≥0 :=
  x * (taggedFragmentLength (decodePath z.1) z.2 (height x s)).toNNReal

theorem scaled_apply (x : ℝ≥0) (e : C(I, ℝ)) (u : I) (s : ℝ≥0) :
    scaled x (⇑e, u) s = x * (taggedFragmentLength e u (height x s)).toNNReal := by
  simp only [scaled, decodePath_coe]

theorem measurable_scaled : Measurable (fun p : ℝ≥0 × ChildSpace => scaled p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro s
  have hh : Measurable (fun p : ℝ≥0 × ChildSpace => height p.1 s) := by
    unfold height
    fun_prop
  exact measurable_fst.mul (CellMeasurability.measurable_taggedFragmentLength.comp
    ((measurable_decodePath.comp measurable_snd.fst).prodMk
      (measurable_snd.snd.prodMk hh))).real_toNNReal

theorem measurable_scaled_start (x : ℝ≥0) : Measurable (scaled x) :=
  measurable_scaled.comp (measurable_const.prodMk measurable_id)

def laws (μ : Measure ChildSpace) (x : ℝ≥0) : Measure (ℝ≥0 → ℝ≥0) :=
  μ.map (scaled x)

theorem measurable_laws (μ : Measure ChildSpace) [IsFiniteMeasure μ]
    (B : Set (ℝ≥0 → ℝ≥0)) (hB : MeasurableSet B) :
    Measurable (fun x => laws μ x B) := by
  simp only [laws, Measure.map_apply (measurable_scaled_start _) hB]
  exact measurable_measure_prodMk_left (hB.preimage measurable_scaled)

theorem laws_probability (μ : Measure ChildSpace) [IsProbabilityMeasure μ] (x : ℝ≥0) :
    IsProbabilityMeasure (laws μ x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaled_start x).aemeasurable).mpr
    inferInstance

theorem height_scale (x r s : ℝ≥0) :
    height x (r ^ (-(1 / 2 : ℝ)) * s) = height (r * x) s := by
  simp only [height, NNReal.coe_mul, NNReal.coe_rpow, Real.rpow_neg r.coe_nonneg,
    Real.sqrt_mul r.coe_nonneg, Real.sqrt_eq_rpow (r : ℝ), div_eq_mul_inv, mul_inv]
  ring

theorem laws_scale (μ : Measure ChildSpace) (x r : ℝ≥0) :
    (laws μ x).map (fun ω s => r * ω (r ^ (-(1 / 2 : ℝ)) * s)) = laws μ (r * x) := by
  have hm : Measurable (fun ω : ℝ≥0 → ℝ≥0 => fun s : ℝ≥0 =>
      r * ω (r ^ (-(1 / 2 : ℝ)) * s)) :=
    measurable_pi_iff.mpr fun _ => measurable_const.mul (measurable_pi_apply _)
  rw [laws, Measure.map_map hm (measurable_scaled_start x), laws]
  congr 1
  funext z s
  simp only [Function.comp_apply, scaled, height_scale, mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω]

def sample (e : Ω → C(I, ℝ)) (U : Ω → I) (ω : Ω) : ChildSpace := (⇑(e ω), U ω)

theorem laws_sample {P : Measure Ω} {Z : Ω → ChildSpace} (hZ : AEMeasurable Z P)
    (x : ℝ≥0) : laws (P.map Z) x = P.map (fun ω => scaled x (Z ω)) :=
  AEMeasurable.map_map_of_aemeasurable (measurable_scaled_start x).aemeasurable hZ

theorem scaled_zero_time (x : ℝ≥0) {e : C(I, ℝ)} {u : I}
    (hf : Lamperti.IsLampertiPath (taggedFragmentLength e u) (e u)) :
    scaled x (⇑e, u) 0 = x := by
  simp [scaled_apply, height, hf.zero]

theorem scaled_antitone (x : ℝ≥0) {e : C(I, ℝ)} {u : I}
    (hf : Lamperti.IsLampertiPath (taggedFragmentLength e u) (e u)) :
    Antitone (scaled x (⇑e, u)) := by
  intro s t h
  rw [scaled_apply, scaled_apply]
  exact mul_le_mul_of_nonneg_left (Real.toNNReal_mono (hf.antitone (height_mono x h)))
    zero_le

end

end LISPowerLaw.Proofs.Paper.PSSMP

end
