module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.BridgeRemainderDensity
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.Limit

/-! Fixed-endpoint bridge density and its tilted Brownian prefix law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- Tilting a Brownian endpoint by the density of a bridge to fixed endpoint `a` changes its law
to the Gaussian endpoint with mean `a * s` and variance `s * (1-s)`. -/
theorem preterminal_endpoint_gaussian_density_measure {s : ℝ≥0} (hs : 0 < s)
    (hs1 : s < 1) (a : ℝ) :
    (ProbabilityTheory.gaussianReal 0 s).withDensity (fun x => ENNReal.ofReal
        ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))) =
      ProbabilityTheory.gaussianReal (a * (s : ℝ)) (s * (1 - s)) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1R : (s : ℝ) < 1 := by exact_mod_cast hs1
  have hrem : 0 < 1 - (s : ℝ) := by linarith
  have hvar : ((s * (1 - s) : ℝ≥0) : ℝ) = (s : ℝ) * (1 - (s : ℝ)) := by
    rw [NNReal.coe_mul, NNReal.coe_sub hs1.le, NNReal.coe_one]
  have hvarpos : 0 < ((s * (1 - s) : ℝ≥0) : ℝ) := by rw [hvar]; positivity
  have hvarne : s * (1 - s) ≠ 0 := by exact_mod_cast hvarpos.ne'
  have hpdf (x : ℝ) :
      ProbabilityTheory.gaussianPDFReal 0 s x *
          ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) =
        ProbabilityTheory.gaussianPDFReal (a * (s : ℝ)) (s * (1 - s)) x := by
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have hsqrt : Real.sqrt (2 * Real.pi * ((s * (1 - s) : ℝ≥0) : ℝ)) =
        Real.sqrt (2 * Real.pi * (s : ℝ)) * Real.sqrt (1 - (s : ℝ)) := by
      rw [hvar]
      calc
        Real.sqrt (2 * Real.pi * ((s : ℝ) * (1 - (s : ℝ)))) =
            Real.sqrt ((2 * Real.pi * (s : ℝ)) * (1 - (s : ℝ))) := by congr 1; ring
        _ = Real.sqrt (2 * Real.pi * (s : ℝ)) * Real.sqrt (1 - (s : ℝ)) := by
          rw [show (2 * Real.pi * (s : ℝ)) * (1 - (s : ℝ)) =
              (1 - (s : ℝ)) * (2 * Real.pi * (s : ℝ)) by ring,
            Real.sqrt_mul hrem.le]
          exact mul_comm _ _
    have hpow : (1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt (1 - (s : ℝ)))⁻¹ := by
      calc
        (1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) =
            (1 - (s : ℝ)) ^ ((-1 : ℝ) / 2) := by congr 1; ring
        _ = Real.sqrt (1 - (s : ℝ)) ^ (-1 : ℝ) :=
          Real.rpow_div_two_eq_sqrt (-1) hrem.le
        _ = (Real.sqrt (1 - (s : ℝ)))⁻¹ := by
          rw [Real.rpow_neg_eq_inv_rpow]
          simp
    have hExp : Real.exp (-(x ^ 2) / (2 * (s : ℝ))) *
        Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2) =
          Real.exp (-((x - a * (s : ℝ)) ^ 2) /
            (2 * (s : ℝ) * (1 - (s : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hsR, ne_of_gt hrem]
      ring
    rw [hsqrt, hpow]
    simp only [sub_zero]
    have hden : 2 * (s : ℝ) * (1 - (s : ℝ)) =
        2 * ((s * (1 - s) : ℝ≥0) : ℝ) := by
      rw [hvar]
      ring
    calc
      (Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * (s : ℝ))) *
          ((Real.sqrt (1 - (s : ℝ)))⁻¹ *
            Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) =
        ((Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ *
          (Real.sqrt (1 - (s : ℝ)))⁻¹) *
          (Real.exp (-(x ^ 2) / (2 * (s : ℝ))) *
            Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi * (s : ℝ)) *
            Real.sqrt (1 - (s : ℝ)))⁻¹ *
          Real.exp (-((x - a * (s : ℝ)) ^ 2) /
            (2 * (s : ℝ) * (1 - (s : ℝ)))) := by
        rw [hExp]
        congr 1
        field_simp
      _ = (Real.sqrt (2 * Real.pi * (s : ℝ)) *
            Real.sqrt (1 - (s : ℝ)))⁻¹ *
          Real.exp (-((x - a * (s : ℝ)) ^ 2) /
            (2 * ((s * (1 - s) : ℝ≥0) : ℝ))) := by
        rw [hden]
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (ne_of_gt hs),
    ProbabilityTheory.gaussianReal_of_var_ne_zero (a * (s : ℝ)) hvarne]
  change (volume.withDensity (ProbabilityTheory.gaussianPDF 0 s)).withDensity
      (ENNReal.ofReal ∘ fun x : ℝ => (1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) =
    volume.withDensity (ProbabilityTheory.gaussianPDF (a * (s : ℝ)) (s * (1 - s)))
  rw [← withDensity_mul (volume : Measure ℝ)
    (ProbabilityTheory.measurable_gaussianPDF 0 s)
    (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable (fun x : ℝ =>
      (1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))))]
  congr 1
  funext x
  change ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 s x) *
      ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) =
    ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal (a * (s : ℝ)) (s * (1 - s)) x)
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 s x)]
  congr 1
  exact hpdf x

/-- The fixed-endpoint preterminal density is normalized against Brownian motion. -/
theorem preterminal_endpoint_density_lintegral_eq_one {s : ℝ≥0} (hs : 0 < s)
    (hs1 : s < 1) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) ∂
        ProbabilityTheory.gaussianReal 0 s = 1 := by
  have h := preterminal_endpoint_gaussian_density_measure hs hs1 a
  have hmass := congrArg (fun μ : Measure ℝ => μ Set.univ) h
  simpa using hmass

/-- The endpoint tilt also has total mass one when evaluated on a Brownian motion. -/
theorem preterminal_endpoint_density_process_lintegral_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)) ∂P = 1 := by
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))
  have hg : Measurable g := by fun_prop
  have hendpoint : P.map (fun ω => W s ω) = ProbabilityTheory.gaussianReal 0 s :=
    (hW.toIsPreBrownianReal.hasLaw_eval s).map_eq
  calc
    ∫⁻ ω, g (W s ω) ∂P = ∫⁻ x, g x ∂ P.map (fun ω => W s ω) := by
      symm
      exact lintegral_map' hg.aemeasurable
        (hW.toIsPreBrownianReal.aemeasurable s)
    _ = 1 := by
      rw [hendpoint]
      exact preterminal_endpoint_density_lintegral_eq_one hs hs1 a

/-- Weighting the Brownian sample space by a fixed-endpoint preterminal density gives a
probability measure. -/
theorem isProbabilityMeasure_preterminal_endpoint_tilt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ) :
    IsProbabilityMeasure (P.withDensity (fun ω => ENNReal.ofReal
      ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))) := by
  have hmass : (P.withDensity (fun ω => ENNReal.ofReal
      ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa using preterminal_endpoint_density_process_lintegral_eq_one hW hs hs1 a
  exact ⟨hmass⟩

/-- The finite-dimensional preterminal law of a bridge to a fixed endpoint is Brownian motion
tilted by the corresponding endpoint density. -/
theorem preterminal_endpoint_bridge_finiteDim_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ)
    (J : Finset (Set.Iic s)) :
    P.map (fun ω =>
      (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
        W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ))) =
      (P.map (fun ω => (J.restrict (fun t => W t ω), W s ω))).withDensity
        (fun z => ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((a - z.2) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))) := by
  let R : Set.Iic s → Ω → ℝ := fun t ω => W t ω - (t : ℝ) / (s : ℝ) * W s ω
  let YR : Ω → (↑J → ℝ) := fun ω => J.restrict (R · ω)
  let endpointB : Ω → ℝ := fun ω => W s ω - (s : ℝ) * W 1 ω
  let endpointW : Ω → ℝ := fun ω => W s ω
  let endpointShiftB : Ω → ℝ := fun ω => endpointB ω + a * (s : ℝ)
  let endpointShiftW : Ω → ℝ := fun ω => endpointW ω
  let F : ((↑J → ℝ) × ℝ) → (↑J → ℝ) × ℝ := fun z =>
    (fun t => z.1 t + (t : ℝ) / (s : ℝ) * z.2, z.2)
  let Shift : (↑J → ℝ) × ℝ → (↑J → ℝ) × ℝ := fun z => (z.1, z.2 + a * (s : ℝ))
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((a - x) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))
  let d : (↑J → ℝ) × ℝ → ℝ≥0∞ := fun z => g z.2
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hFfirst : Measurable (fun z : (↑J → ℝ) × ℝ =>
      fun t => z.1 t + (t : ℝ) / (s : ℝ) * z.2) := by
    apply measurable_pi_iff.mpr
    intro t
    exact ((measurable_pi_apply t).comp measurable_fst).add
      (measurable_const.mul measurable_snd)
  have hF : Measurable F := hFfirst.prodMk measurable_snd
  have hShift : Measurable Shift := measurable_fst.prodMk
    (measurable_snd.add_const (a * (s : ℝ)))
  have hg : Measurable g := by fun_prop
  have hd : Measurable d := hg.comp measurable_snd
  have hR : AEMeasurable YR P := by
    apply aemeasurable_pi_iff.mpr
    intro t
    exact ((hW.toIsPreBrownianReal.aemeasurable t).sub
      ((hW.toIsPreBrownianReal.aemeasurable s).const_mul _))
  have hEndpointB : AEMeasurable endpointB P :=
    (hW.toIsPreBrownianReal.aemeasurable s).sub
      ((hW.toIsPreBrownianReal.aemeasurable 1).const_mul _)
  have hEndpointW : AEMeasurable endpointW P := hW.toIsPreBrownianReal.aemeasurable s
  have hPairB : AEMeasurable (fun ω => (YR ω, endpointB ω)) P := hR.prodMk hEndpointB
  have hPairW : AEMeasurable (fun ω => (YR ω, endpointW ω)) P := hR.prodMk hEndpointW
  have hBridgeEq :
      (fun ω => (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
        endpointShiftB ω)) = fun ω => F (Shift (YR ω, endpointB ω)) := by
    funext ω
    apply Prod.ext
    · funext t
      dsimp [F, Shift, endpointShiftB, endpointB, YR, R]
      field_simp [hsR.ne']
      ring
    · rfl
  have hBrownianEq :
      (fun ω => (J.restrict (fun t => W t ω), endpointShiftW ω)) =
        fun ω => F (YR ω, endpointW ω) := by
    funext ω
    apply Prod.ext
    · funext t
      dsimp [F, endpointShiftW, endpointW, YR, R]
      field_simp [hsR.ne']
      ring
    · rfl
  have hBridgeLaw : P.map (fun ω => (YR ω, endpointB ω)) =
      (P.map YR).prod (ProbabilityTheory.gaussianReal 0 (s * (1 - s))) :=
    brownian_bridgeResidual_prefix_bridgeEndpoint_joint_law hW hs hs1 J
  have hShiftedBridgeLaw : P.map (fun ω => Shift (YR ω, endpointB ω)) =
      (P.map YR).prod (ProbabilityTheory.gaussianReal (a * (s : ℝ)) (s * (1 - s))) := by
    calc
      P.map (fun ω => Shift (YR ω, endpointB ω)) =
          (P.map (fun ω => (YR ω, endpointB ω))).map Shift := by
            symm
            exact AEMeasurable.map_map_of_aemeasurable hShift.aemeasurable hPairB
      _ = ((P.map YR).prod (ProbabilityTheory.gaussianReal 0 (s * (1 - s)))).map Shift := by
            rw [hBridgeLaw]
      _ = (P.map YR).prod
          ((ProbabilityTheory.gaussianReal 0 (s * (1 - s))).map
            (fun x => x + a * (s : ℝ))) := by
            change ((P.map YR).prod
              (ProbabilityTheory.gaussianReal 0 (s * (1 - s)))).map
                (Prod.map id (fun x => x + a * (s : ℝ))) = _
            simpa using (Measure.map_prod_map (P.map YR)
              (ProbabilityTheory.gaussianReal 0 (s * (1 - s))) measurable_id
              (measurable_id.add_const (a * (s : ℝ)))).symm
      _ = _ := by
            have hmean := ProbabilityTheory.gaussianReal_map_add_const
              (μ := 0) (v := s * (1 - s)) (a * (s : ℝ))
            simpa [zero_add] using congrArg (fun μ : Measure ℝ => (P.map YR).prod μ) hmean
  have hBrownianLaw : P.map (fun ω => (YR ω, endpointW ω)) =
      (P.map YR).prod (ProbabilityTheory.gaussianReal 0 s) :=
    brownian_bridgeResidual_prefix_endpoint_joint_law hW hs J
  have hShiftedBrownianLaw :
      (P.map (fun ω => (YR ω, endpointW ω))).withDensity d =
        (P.map YR).prod (ProbabilityTheory.gaussianReal (a * (s : ℝ))
          (s * (1 - s))) := by
    have hprod : (P.map YR).prod ((ProbabilityTheory.gaussianReal 0 s).withDensity g) =
        ((P.map YR).prod (ProbabilityTheory.gaussianReal 0 s)).withDensity d := by
      simpa [d] using MeasureTheory.prod_withDensity_right (μ := P.map YR)
        (ν := ProbabilityTheory.gaussianReal 0 s) hg
    have htilt := preterminal_endpoint_gaussian_density_measure hs hs1 a
    calc
      (P.map (fun ω => (YR ω, endpointW ω))).withDensity d =
          ((P.map YR).prod (ProbabilityTheory.gaussianReal 0 s)).withDensity d := by
            rw [hBrownianLaw]
      _ = (P.map YR).prod ((ProbabilityTheory.gaussianReal 0 s).withDensity g) := by
            rw [hprod.symm]
      _ = (P.map YR).prod (ProbabilityTheory.gaussianReal (a * (s : ℝ))
            (s * (1 - s))) := by
            exact congrArg (fun μ : Measure ℝ => (P.map YR).prod μ) htilt
  have hbridgeMap : P.map (fun ω =>
      (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
        endpointShiftB ω)) =
      ((P.map YR).prod (ProbabilityTheory.gaussianReal (a * (s : ℝ))
        (s * (1 - s)))).map F := by
    calc
      P.map (fun ω =>
          (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
            endpointShiftB ω)) = P.map (fun ω => F (Shift (YR ω, endpointB ω))) := by
              rw [hBridgeEq]
      _ = (P.map (fun ω => Shift (YR ω, endpointB ω))).map F := by
              symm
              exact AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
                (hShift.aemeasurable.comp_aemeasurable hPairB)
      _ = ((P.map YR).prod (ProbabilityTheory.gaussianReal (a * (s : ℝ))
            (s * (1 - s)))).map F := by
              exact congrArg (fun μ => μ.map F) hShiftedBridgeLaw
  have hBrownianMap :
      (P.map (fun ω => (YR ω, endpointW ω))).map F =
        P.map (fun ω => (J.restrict (fun t => W t ω), W s ω)) := by
    calc
      (P.map (fun ω => (YR ω, endpointW ω))).map F =
          P.map (fun ω => F (YR ω, endpointW ω)) := by
            simpa only [Function.comp_def] using
              AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hPairW
      _ = P.map (fun ω => (J.restrict (fun t => W t ω), W s ω)) := by
            simpa [endpointW, endpointShiftW] using congrArg
              (fun f => P.map f) hBrownianEq.symm
  have hInvariant : d ∘ F = d := by
    funext z
    simp [d, F, g]
  have hweightedMap :
      ((P.map (fun ω => (YR ω, endpointW ω))).withDensity d).map F =
        (P.map (fun ω => (J.restrict (fun t => W t ω), W s ω))).withDensity d := by
    calc
      ((P.map (fun ω => (YR ω, endpointW ω))).withDensity d).map F =
          ((P.map (fun ω => (YR ω, endpointW ω))).withDensity (d ∘ F)).map F := by
            rw [hInvariant]
      _ = ((P.map (fun ω => (YR ω, endpointW ω))).map F).withDensity d :=
            map_withDensity_comp F hF d hd
      _ = _ := congrArg (fun μ => μ.withDensity d) hBrownianMap
  calc
    P.map (fun ω =>
        (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
          endpointShiftB ω)) =
        (P.map (fun ω => (J.restrict (fun t => W t ω), W s ω))).withDensity d := by
      calc
        _ = ((P.map YR).prod (ProbabilityTheory.gaussianReal (a * (s : ℝ))
            (s * (1 - s)))).map F := hbridgeMap
        _ = ((P.map (fun ω => (YR ω, endpointW ω))).withDensity d).map F :=
          congrArg (fun μ => μ.map F) hShiftedBrownianLaw.symm
        _ = _ := hweightedMap
/-- The joint finite-dimensional endpoint-shift law is the Brownian law under the normalized
endpoint tilt on the sample space. -/
theorem preterminal_endpoint_bridge_finiteDim_eq_tilted_brownian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ)
    (J : Finset (Set.Iic s)) :
    P.map (fun ω =>
      (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
        W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ))) =
      (P.withDensity (fun ω => ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
          (fun ω => (J.restrict (fun t => W t ω), W s ω)) := by
  let X : Ω → (↑J → ℝ) × ℝ := fun ω =>
    (J.restrict (fun t => W t ω), W s ω)
  let d : (↑J → ℝ) × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((a - z.2) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))
  have hX : AEMeasurable X P :=
    (aemeasurable_pi_iff.mpr (fun t : ↑J =>
      hW.toIsPreBrownianReal.aemeasurable t.1)).prodMk
      (hW.toIsPreBrownianReal.aemeasurable s)
  have hd : Measurable d := by fun_prop
  let Xm : Ω → (↑J → ℝ) × ℝ := hX.mk
  have hXm : Measurable Xm := hX.measurable_mk
  have hae : X =ᵐ[P] Xm := hX.ae_eq_mk
  have hdens : d ∘ X =ᵐ[P] d ∘ Xm := hae.mono fun ω hω => congrArg d hω
  have haeTilt : X =ᵐ[P.withDensity (d ∘ Xm)] Xm :=
    (withDensity_absolutelyContinuous P (d ∘ Xm)).ae_le hae
  have haeTiltX : X =ᵐ[P.withDensity (d ∘ X)] Xm :=
    (withDensity_absolutelyContinuous P (d ∘ X)).ae_le hae
  calc
    P.map (fun ω =>
        (J.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
          W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ))) = (P.map X).withDensity d :=
      preterminal_endpoint_bridge_finiteDim_density hW hs hs1 a J
    _ = (P.map Xm).withDensity d := by rw [Measure.map_congr hae]
    _ = (P.withDensity (d ∘ Xm)).map Xm := (map_withDensity_comp Xm hXm d hd).symm
    _ = (P.withDensity (d ∘ X)).map Xm := by rw [withDensity_congr_ae hdens]
    _ = (P.withDensity (d ∘ X)).map X := Measure.map_congr haeTiltX.symm

/-- The full endpoint-shifted bridge prefix law is Brownian prefix law under the normalized
fixed-endpoint tilt. -/
theorem preterminal_endpoint_bridge_stoppedPath_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ) :
    P.map (fun ω => (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
        (preterminalTimeMap s (le_of_lt (by exact_mod_cast hs1))) ) =
      (P.withDensity (fun ω => ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
        (preterminalBrownianPath hcont s (le_of_lt (by exact_mod_cast hs1))) := by
  let hsle : s ≤ 1 := le_of_lt hs1
  let Q : Measure Ω := P.withDensity (fun ω => ENNReal.ofReal
    ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))
  have hQ : IsProbabilityMeasure Q := by
    simpa [Q] using isProbabilityMeasure_preterminal_endpoint_tilt hW hs hs1 a
  let τ : I → Set.Iic s := fun u => ⟨preterminalTimeNN s u, by
    change Real.toNNReal ((s : ℝ) * (u : ℝ)) ≤ s
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg s) u.2.2⟩
  have hτ : ∀ u : I, (preterminalTimeMap s hsle u : ℝ) = (τ u : ℝ) := by
    intro u
    change (s : ℝ) * (u : ℝ) = (Real.toNNReal ((s : ℝ) * (u : ℝ)) : ℝ)
    exact (Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg s) u.2.1)).symm
  have htimeNN : ∀ u : I,
      ((preterminalTimeMap s hsle u : I) : ℝ).toNNReal = preterminalTimeNN s u := by
    intro u
    change Real.toNNReal ((s : ℝ) * (u : ℝ)) = preterminalTimeNN s u
    rfl
  let X : Ω → C(I, ℝ) := fun ω =>
    (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp (preterminalTimeMap s hsle)
  let Y : Ω → C(I, ℝ) := preterminalBrownianPath hcont s hsle
  have hX : AEMeasurable X P := by
    apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
    intro u
    have hu : AEMeasurable (fun ω => W (τ u) ω) P :=
      hW.toIsPreBrownianReal.aemeasurable (τ u)
    have h1 : AEMeasurable (fun ω => W 1 ω) P :=
      hW.toIsPreBrownianReal.aemeasurable 1
    have heq : (fun ω => X ω u) = fun ω => W (τ u) ω - (τ u : ℝ) * W 1 ω +
        a * (τ u : ℝ) := by
      funext ω
      change bridgePath W hcont ω (preterminalTimeMap s hsle u) +
        a * ((preterminalTimeMap s hsle u : I) : ℝ) = _
      rw [bridgePath]
      change W (((preterminalTimeMap s hsle u : I) : ℝ).toNNReal) ω -
        ((preterminalTimeMap s hsle u : I) : ℝ) * W 1 ω +
        a * ((preterminalTimeMap s hsle u : I) : ℝ) = _
      rw [htimeNN u, hτ u]
    exact heq ▸ (hu.sub (h1.const_mul (τ u : ℝ))).add_const (a * (τ u : ℝ))
  have hY : AEMeasurable Y Q := by
    apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
    intro u
    have hu : AEMeasurable (fun ω => W (τ u) ω) Q :=
      (hW.toIsPreBrownianReal.aemeasurable (τ u)).mono_ac
        (withDensity_absolutelyContinuous P _)
    simpa [Y, preterminalBrownianPath, preterminalTimeNN, τ] using hu
  refine @LISPowerLaw.Proofs.LawTransfer.continuousPath_map_eq_of_finDim_map_eq
      Ω Ω inferInstance inferInstance P Q inferInstance hQ X Y hX hY ?_
  intro J
  let K : Finset (Set.Iic s) := J.image τ
  let L : (↑K → ℝ) × ℝ → (↑J → ℝ) := fun z u =>
    z.1 ⟨τ u, Finset.mem_image.mpr ⟨u, u.property, rfl⟩⟩
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro u
    exact (measurable_pi_apply
      (⟨τ u, Finset.mem_image.mpr ⟨u, u.property, rfl⟩⟩ : ↑K)).comp measurable_fst
  have hBridgePair : AEMeasurable (fun ω =>
      (K.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
        W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ))) P := by
    have hEndpoint := ((hW.toIsPreBrownianReal.aemeasurable s).sub
      ((hW.toIsPreBrownianReal.aemeasurable 1).const_mul (s : ℝ))).add_const
        (a * (s : ℝ))
    apply (aemeasurable_pi_iff.mpr ?_).prodMk hEndpoint
    intro t
    exact ((hW.toIsPreBrownianReal.aemeasurable t.1).sub
      ((hW.toIsPreBrownianReal.aemeasurable 1).const_mul (t : ℝ))).add_const
        (a * (t : ℝ))
  have hBrownianPair : AEMeasurable (fun ω =>
      (K.restrict (fun t => W t ω), W s ω)) Q := by
    apply (aemeasurable_pi_iff.mpr ?_).prodMk
      ((hW.toIsPreBrownianReal.aemeasurable s).mono_ac
        (withDensity_absolutelyContinuous P _))
    intro t
    exact (hW.toIsPreBrownianReal.aemeasurable t.1).mono_ac
      (withDensity_absolutelyContinuous P _)
  have hpair := preterminal_endpoint_bridge_finiteDim_eq_tilted_brownian
    hW hs hs1 a K
  have hXcoord (ω : Ω) (u : I) :
      X ω u = W (τ u) ω - (τ u : ℝ) * W 1 ω + a * (τ u : ℝ) := by
    change bridgePath W hcont ω (preterminalTimeMap s hsle u) +
      a * ((preterminalTimeMap s hsle u : I) : ℝ) = _
    rw [bridgePath]
    change W (((preterminalTimeMap s hsle u : I) : ℝ).toNNReal) ω -
      ((preterminalTimeMap s hsle u : I) : ℝ) * W 1 ω +
      a * ((preterminalTimeMap s hsle u : I) : ℝ) = _
    rw [htimeNN u, hτ u]
  have hYcoord (ω : Ω) (u : I) : Y ω u = W (τ u) ω := by
    change W (preterminalTimeNN s u) ω = _
    rfl
  have hmapB : P.map (fun ω => J.restrict (fun u => X ω u)) =
      (P.map (fun ω =>
        (K.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
          W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ)))).map L := by
    symm
    calc
      (P.map (fun ω =>
          (K.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
            W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ)))).map L =
          P.map (fun ω => L
            (K.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
              W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ))) :=
        AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hBridgePair
      _ = P.map (fun ω => J.restrict (fun u => X ω u)) := by
        apply Measure.map_congr
        filter_upwards with ω
        funext u
        simp [L, K, hXcoord]
  have hmapY : Q.map (fun ω => J.restrict (fun u => Y ω u)) =
      (Q.map (fun ω => (K.restrict (fun t => W t ω), W s ω))).map L := by
    symm
    calc
      (Q.map (fun ω => (K.restrict (fun t => W t ω), W s ω))).map L =
          Q.map (fun ω => L (K.restrict (fun t => W t ω), W s ω)) :=
        AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hBrownianPair
      _ = Q.map (fun ω => J.restrict (fun u => Y ω u)) := by
        apply Measure.map_congr
        filter_upwards with ω
        funext u
        simp [L, K, hYcoord]
  calc
    P.map (fun ω => J.restrict (fun u => X ω u)) =
        (P.map (fun ω =>
          (K.restrict (fun t => W t ω - (t : ℝ) * W 1 ω + a * (t : ℝ)),
            W s ω - (s : ℝ) * W 1 ω + a * (s : ℝ)))).map L := hmapB
    _ = (Q.map (fun ω => (K.restrict (fun t => W t ω), W s ω))).map L := by
      rw [hpair]
    _ = Q.map (fun ω => J.restrict (fun u => Y ω u)) := hmapY.symm
end LISPowerLaw.Proofs.BridgeDecomp

end
