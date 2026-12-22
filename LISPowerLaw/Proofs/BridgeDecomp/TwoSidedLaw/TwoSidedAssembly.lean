module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.EndpointBridgeDensity

/-! Algebraic links used when the second hit is read from the reversed bridge remainder. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp
/-- Unit-time parametrization of the reversed segment `[s,1]`. -/
noncomputable def reversePostterminalTimeMap (s : I) : C(I, I) := by
  have htime : Continuous (fun u : I => (s : ℝ) +
      (1 - (s : ℝ)) * (1 - (u : ℝ))) :=
    continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_subtypeVal))
  refine ⟨fun u => ⟨(s : ℝ) + (1 - (s : ℝ)) * (1 - (u : ℝ)), ?_⟩,
    htime.subtype_mk (fun u => ?_)⟩
  · constructor <;> nlinarith [s.2.1, s.2.2, u.2.1, u.2.2]
  · constructor <;> nlinarith [s.2.1, s.2.2, u.2.1, u.2.2]

/-- Unit-time parametrization of the subinterval `[a,1]`. -/
noncomputable def postHitTimeMap (a : I) : C(I, I) := by
  have htime : Continuous (fun u : I => (a : ℝ) +
      (1 - (a : ℝ)) * (u : ℝ)) :=
    continuous_const.add (continuous_const.mul continuous_subtypeVal)
  refine ⟨fun u => ⟨(a : ℝ) + (1 - (a : ℝ)) * (u : ℝ), ?_⟩,
    htime.subtype_mk (fun u => ?_)⟩
  · constructor <;> nlinarith [a.2.1, a.2.2, u.2.1, u.2.2]
  · constructor <;> nlinarith [a.2.1, a.2.2, u.2.1, u.2.2]

/-- The path-space law of a Brownian prefix under the fixed-endpoint bridge density. -/
noncomputable def endpointTiltedPrefixPathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : ℝ≥0) (hs1 : s < 1) (a : ℝ) :
    Measure C(I, ℝ) :=
  ((P.withDensity (fun ω => ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
      (preterminalBrownianPath hcont s (le_of_lt (by exact_mod_cast hs1))))
/-- Reversing the normalized postterminal bridge remainder and adding its endpoint slope
recovers the reversed original segment, with the segment's vertical scale removed. -/
theorem reverse_normalizedBridgeRemainder_endpointShift
    (f : C(I, ℝ)) (s : I) (hs : (s : ℝ) < 1) (y : ℝ)
    (hlevel : f s = -y) :
    endpointShiftedBridgePath
        (reversePath (normalizedBridgeRemainder s hs f))
        (-y / Real.sqrt (1 - (s : ℝ))) =
      ContinuousMap.const I (Real.sqrt (1 - (s : ℝ)))⁻¹ *
        f.comp (reversePostterminalTimeMap s) := by
  apply ContinuousMap.ext
  intro u
  simp only [endpointShiftedBridgePath, add_apply, smul_apply,
    ContinuousMap.coe_mk, mul_apply, ContinuousMap.const_apply,
    reversePath, ContinuousMap.comp_apply, reversePoint,
    normalizedBridgeRemainder, sub_apply, reversePostterminalTimeMap]
  rw [hlevel]
  have hsqrt : Real.sqrt (1 - (s : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by linarith))
  simp
  field_simp [hsqrt]
  ring

/-- After the first split, reversing and shifting the remainder turns the bridge remainder after
the relative second-hit time into the reversed segment between the two barrier hits. -/
theorem endpointShiftedBridgeRemainder_reverseSegment_formula
    (f : C(I, ℝ)) (s α : I) (hs1 : (s : ℝ) < 1) (hα1 : (α : ℝ) < 1)
    (y : ℝ) (hslevel : f s = -y) (hαlevel : f (reversePostterminalTimeMap s α) = -y)
    (u : I) :
    endpointShiftedBridgeRemainder α hα1 (-y / Real.sqrt (1 - (s : ℝ)))
      (endpointShiftedBridgePath
        (reversePath (normalizedBridgeRemainder s hs1 f))
        (-y / Real.sqrt (1 - (s : ℝ)))) u =
      (f (reversePostterminalTimeMap s (postHitTimeMap α u)) + y) /
        (Real.sqrt (1 - (s : ℝ)) * Real.sqrt (1 - (α : ℝ))) := by
  rw [endpointShiftedBridgeRemainder_eq_standard]
  have hsqrt : Real.sqrt (1 - (s : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hαsqrt : Real.sqrt (1 - (α : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hαlevel' : f ⟨(s : ℝ) + (1 - (s : ℝ)) * (1 - (α : ℝ)),
      by constructor <;> nlinarith [s.2.1, s.2.2, α.2.1, α.2.2]⟩ = -y := by
    simpa [reversePostterminalTimeMap] using hαlevel
  simp [normalizedBridgeRemainder, reversePath, reversePoint,
    reversePostterminalTimeMap, postHitTimeMap, hslevel, hαlevel']
  field_simp [hsqrt, hαsqrt]
  ring

/-- If the relative reverse time corresponds to `t`, the remaining bridge after the second hit is
the reversed middle segment with its usual square-root normalization. -/
theorem endpointShiftedBridgeRemainder_reverseMiddleSegment
    (f : C(I, ℝ)) (s t α : I) (hst : (s : ℝ) < t) (ht1 : (t : ℝ) < 1)
    (hα1 : (α : ℝ) < 1)
    (hα : (α : ℝ) = (1 - (t : ℝ)) / (1 - (s : ℝ))) (y : ℝ)
    (hslevel : f s = -y) (htlevel : f t = -y) (u : I) :
    endpointShiftedBridgeRemainder α hα1 (-y / Real.sqrt (1 - (s : ℝ)))
      (endpointShiftedBridgePath
        (reversePath (normalizedBridgeRemainder s (by linarith) f))
        (-y / Real.sqrt (1 - (s : ℝ)))) u =
      (f (reversePostterminalTimeMap s (postHitTimeMap α u)) + y) /
        Real.sqrt ((t : ℝ) - (s : ℝ)) := by
  have hs1 : (s : ℝ) < 1 := lt_trans hst ht1
  have hden : 1 - (s : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have htime : reversePostterminalTimeMap s α = t := by
    apply Subtype.ext
    change (s : ℝ) + (1 - (s : ℝ)) * (1 - (α : ℝ)) = (t : ℝ)
    rw [hα]
    field_simp [hden]
    ring
  have hαlevel : f (reversePostterminalTimeMap s α) = -y := by
    rw [htime]
    exact htlevel
  have hprod : (1 - (s : ℝ)) * (1 - (α : ℝ)) = (t : ℝ) - (s : ℝ) := by
    rw [hα]
    field_simp [hden]
    ring
  have hscale : Real.sqrt (1 - (s : ℝ)) * Real.sqrt (1 - (α : ℝ)) =
      Real.sqrt ((t : ℝ) - (s : ℝ)) := by
    rw [← Real.sqrt_mul (by linarith) (1 - (α : ℝ)), hprod]
  rw [endpointShiftedBridgeRemainder_reverseSegment_formula
    f s α hs1 hα1 y hslevel hαlevel u, hscale]

/-- Splitting the reversed first remainder at its first rescaled hit and reversing that final
remainder recovers the original bridge's normalized middle piece. -/
theorem reverse_second_splitRemainder_eq_midPiece
    (f : C(I, ℝ)) (y : ℝ)
    (hgap : fwdHit f y < bwdHit f y)
    (hstart : -y < f 0) (hend : -y < f 1) :
    let s := fwdHit f y
    let t := bwdHit f y
    let hs1 : (s : ℝ) < 1 := by
      have hst : (s : ℝ) < (t : ℝ) := by
        exact_mod_cast (show s < t by simpa [s, t] using hgap)
      exact lt_of_lt_of_le hst t.property.2
    let α : I := ⟨(1 - (t : ℝ)) / (1 - (s : ℝ)), by
      constructor
      · exact div_nonneg (sub_nonneg.mpr (t.property.2))
          (sub_nonneg.mpr (le_of_lt hs1))
      · rw [div_le_one (by linarith : 0 < 1 - (s : ℝ))]
        have hgapR : (s : ℝ) < (t : ℝ) := by exact_mod_cast hgap
        nlinarith [hgapR]⟩
    reversePath (endpointShiftedBridgeRemainder α (by
      dsimp [α]
      rw [div_lt_one (by linarith : 0 < 1 - (s : ℝ))]
      exact sub_lt_sub_left (show (s : ℝ) < (t : ℝ) by exact_mod_cast hgap) 1)
      (-y / Real.sqrt (1 - (s : ℝ)))
      (endpointShiftedBridgePath
        (reversePath (normalizedBridgeRemainder s hs1 f))
        (-y / Real.sqrt (1 - (s : ℝ))))) = midPiece f y := by
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  have hHit : {v : I | f v ≤ -y}.Nonempty := by
    obtain ⟨u, v, hu, hv, huv⟩ :=
      (fwdHit_lt_bwdHit_iff_two_hits.mp hgap)
    exact ⟨u, hu⟩
  have hslevel : f s = -y := fwdHit_eq_level hHit hstart
  have htlevel : f t = -y := bwdHit_eq_level hHit hend
  have hgapR : (s : ℝ) < (t : ℝ) := by exact_mod_cast hgap
  have hs1 : (s : ℝ) < 1 := by
    exact lt_of_lt_of_le hgapR t.property.2
  have ht1 : (t : ℝ) < 1 := by
    have hne : t ≠ 1 := by
      intro heq
      have hval : f 1 ≤ -y := by simpa [s, t, heq] using bwdHit_spec hHit
      linarith
    have hneR : (t : ℝ) ≠ 1 := by
      intro hval
      apply hne
      exact Subtype.ext hval
    exact lt_of_le_of_ne t.property.2 hneR
  let α : I := ⟨(1 - (t : ℝ)) / (1 - (s : ℝ)), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr t.property.2)
        (le_of_lt (by linarith : 0 < 1 - (s : ℝ)))
    · rw [div_le_one (by linarith : 0 < 1 - (s : ℝ))]
      nlinarith [hgapR]⟩
  have hα1 : (α : ℝ) < 1 := by
    dsimp [α]
    rw [div_lt_one (by linarith : 0 < 1 - (s : ℝ))]
    exact sub_lt_sub_left hgapR 1
  have hα : (α : ℝ) = (1 - (t : ℝ)) / (1 - (s : ℝ)) := rfl
  have hαlevel : f (reversePostterminalTimeMap s α) = -y := by
    have htime : reversePostterminalTimeMap s α = t := by
      apply Subtype.ext
      change (s : ℝ) + (1 - (s : ℝ)) * (1 - (α : ℝ)) = (t : ℝ)
      rw [hα]
      field_simp [ne_of_gt (by linarith : 0 < 1 - (s : ℝ))]
      ring
    rw [htime]
    exact htlevel
  dsimp
  funext u
  have htime : reversePostterminalTimeMap s
      (postHitTimeMap α (reversePoint u)) =
      ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ), by
        constructor <;> nlinarith [s.property.1, s.property.2,
          t.property.1, t.property.2, u.property.1, u.property.2]⟩ := by
    apply Subtype.ext
    change (s : ℝ) + (1 - (s : ℝ)) *
      (1 - ((α : ℝ) + (1 - (α : ℝ)) * (1 - (u : ℝ)))) =
      (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)
    rw [hα]
    field_simp [ne_of_gt (by linarith : 0 < 1 - (s : ℝ))]
    ring
  have hformula := endpointShiftedBridgeRemainder_reverseMiddleSegment
    f s t α hgapR (by exact_mod_cast ht1) hα1 hα
    y hslevel htlevel (reversePoint u)
  change endpointShiftedBridgeRemainder α hα1
      (-y / Real.sqrt (1 - (s : ℝ)))
      (endpointShiftedBridgePath
        (reversePath (normalizedBridgeRemainder s hs1 f))
        (-y / Real.sqrt (1 - (s : ℝ)))) (reversePoint u) =
    (f (Set.projIcc 0 1 zero_le_one
      ((1 - (u : ℝ)) * (fwdHit f y : ℝ) + (u : ℝ) * (bwdHit f y : ℝ))) + y) /
      Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))
  rw [hformula]
  have hproj : Set.projIcc 0 1 zero_le_one
      ((1 - (u : ℝ)) * (fwdHit f y : ℝ) + (u : ℝ) * (bwdHit f y : ℝ)) =
      ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ), by
        constructor <;> nlinarith [s.property.1, s.property.2,
          t.property.1, t.property.2, u.property.1, u.property.2]⟩ := by
    have hmem : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ∈
        Set.Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [s.property.1, s.property.2,
        t.property.1, t.property.2, u.property.1, u.property.2]
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
  rw [htime, hproj]

/-- At a deterministic split, the endpoint-shifted bridge prefix and normalized remainder have
the product law obtained by tilting the Brownian prefix and leaving an independent standard
bridge. -/
theorem map_endpointShiftedBridgePath_split_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ) :
    P.map (fun ω =>
      ((endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
        (bridgePrefixTimeMap ⟨(s : ℝ), NNReal.coe_nonneg s,
          le_of_lt (by exact_mod_cast hs1)⟩),
        endpointShiftedBridgeRemainder
          ⟨(s : ℝ), NNReal.coe_nonneg s, le_of_lt (by exact_mod_cast hs1)⟩
          (by exact_mod_cast hs1) a
          (endpointShiftedBridgePath (bridgePath W hcont ω) a))) =
      ((P.withDensity (fun ω => ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
          (preterminalBrownianPath hcont s (le_of_lt (by exact_mod_cast hs1)))).prod
        (P.map fun ω => bridgePath W hcont ω) := by
  let sI : I := ⟨(s : ℝ), NNReal.coe_nonneg s,
    le_of_lt (by exact_mod_cast hs1)⟩
  have hsI1 : (sI : ℝ) < 1 := by exact_mod_cast hs1
  have hsplit := map_endpointShiftedBridgePath_split_eq_prod hW hcont sI hsI1 a
  have hprefix := preterminal_endpoint_bridge_stoppedPath_density
    hW hcont hs hs1 a
  have hrem := map_endpointShiftedBridgeRemainder_eq_bridge hW hcont sI hsI1 a
  have htime : bridgePrefixTimeMap sI =
      preterminalTimeMap s (le_of_lt (by exact_mod_cast hs1)) := by
    ext u
    change (sI : ℝ) * (u : ℝ) = (s : ℝ) * (u : ℝ)
    rfl
  calc
    P.map (fun ω =>
        ((endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
          (bridgePrefixTimeMap sI),
          endpointShiftedBridgeRemainder sI hsI1 a
            (endpointShiftedBridgePath (bridgePath W hcont ω) a))) =
        (P.map (fun ω => (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
          (bridgePrefixTimeMap sI))).prod
          (P.map fun ω => endpointShiftedBridgeRemainder sI hsI1 a
            (endpointShiftedBridgePath (bridgePath W hcont ω) a)) := hsplit
    _ = ((P.withDensity (fun ω => ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
            (preterminalBrownianPath hcont s (le_of_lt (by exact_mod_cast hs1)))).prod
          (P.map fun ω => bridgePath W hcont ω) := by
      rw [htime, hprefix, hrem]

/-- Every measurable observable of the endpoint-shifted prefix and normalized remainder obeys
the deterministic split law, including observables that do not factor across the two paths. -/
theorem lintegral_endpointShiftedBridgePath_split_density
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    {s : ℝ≥0} (hs : 0 < s) (hs1 : s < 1) (a : ℝ)
    (G : C(I, ℝ) × C(I, ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, G
      ((endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
          (bridgePrefixTimeMap ⟨(s : ℝ), NNReal.coe_nonneg s,
            le_of_lt (by exact_mod_cast hs1)⟩),
        endpointShiftedBridgeRemainder
          ⟨(s : ℝ), NNReal.coe_nonneg s,
            le_of_lt (by exact_mod_cast hs1)⟩
          (by exact_mod_cast hs1) a
          (endpointShiftedBridgePath (bridgePath W hcont ω) a)) ∂P =
      ∫⁻ z, G z ∂((P.withDensity (fun ω => ENNReal.ofReal
        ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
          (preterminalBrownianPath hcont s
            (le_of_lt (by exact_mod_cast hs1)))).prod
        (P.map fun ω => bridgePath W hcont ω) := by
  let sI : I := ⟨(s : ℝ), NNReal.coe_nonneg s,
    le_of_lt (by exact_mod_cast hs1)⟩
  let L : Ω → C(I, ℝ) := fun ω =>
    (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
      (bridgePrefixTimeMap sI)
  let R : Ω → C(I, ℝ) := fun ω =>
    endpointShiftedBridgeRemainder sI (by exact_mod_cast hs1) a
      (endpointShiftedBridgePath (bridgePath W hcont ω) a)
  have hbridge : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  let Tprefix : C(I, ℝ) → C(I, ℝ) := fun f =>
    f.comp (bridgePrefixTimeMap sI) + a •
      ⟨fun t : I => (bridgePrefixTimeMap sI t : ℝ),
        continuous_subtypeVal.comp (bridgePrefixTimeMap sI).continuous⟩
  have hTprefix : Measurable Tprefix := by fun_prop
  have hL : AEMeasurable L P := by
    have heq : (fun ω => Tprefix (bridgePath W hcont ω)) = L := by
      funext ω
      apply ContinuousMap.ext
      intro t
      simp [Tprefix, L, endpointShiftedBridgePath]
    rw [← heq]
    exact hTprefix.comp_aemeasurable hbridge
  let φ : C(I, I) := by
    have htime : Continuous (fun t : I => (sI : ℝ) +
        (1 - (sI : ℝ)) * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul continuous_subtypeVal)
    refine ⟨fun t => ⟨(sI : ℝ) + (1 - (sI : ℝ)) * (t : ℝ), ?_⟩,
      htime.subtype_mk (fun t => ?_)⟩
    · constructor <;> nlinarith [sI.2.1, sI.2.2, t.2.1, t.2.2, hs1]
    · constructor <;> nlinarith [sI.2.1, sI.2.2, t.2.1, t.2.2, hs1]
  let θ : C(I, ℝ) := ⟨fun t => 1 - (t : ℝ),
    continuous_const.sub continuous_subtypeVal⟩
  let Trem : C(I, ℝ) → C(I, ℝ) := fun f =>
    ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
      (f.comp φ - ContinuousMap.const I (f sI) * θ)
  have hTrem : Measurable Trem := by fun_prop
  have hR : AEMeasurable R P := by
    have heq : (fun ω => Trem (bridgePath W hcont ω)) = R := by
      funext ω
      apply ContinuousMap.ext
      intro t
      change (Trem (bridgePath W hcont ω)) t =
        endpointShiftedBridgeRemainder sI (by exact_mod_cast hs1) a
          (endpointShiftedBridgePath (bridgePath W hcont ω) a) t
      rw [endpointShiftedBridgeRemainder_eq_standard]
      simp [Trem, normalizedBridgeRemainder, φ, θ, sI]
    rw [← heq]
    exact hTrem.comp_aemeasurable hbridge
  have hpair : AEMeasurable (fun ω => (L ω, R ω)) P := hL.prodMk hR
  have hmap := map_endpointShiftedBridgePath_split_density hW hcont hs hs1 a
  have hmap' : P.map (fun ω => (L ω, R ω)) =
      ((P.withDensity (fun ω => ENNReal.ofReal
        ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2)))).map
          (preterminalBrownianPath hcont s
            (le_of_lt (by exact_mod_cast hs1)))).prod
        (P.map fun ω => bridgePath W hcont ω) := by
    simpa [L, R, sI] using hmap
  calc
    ∫⁻ ω, G (L ω, R ω) ∂P = ∫⁻ z, G z ∂P.map (fun ω => (L ω, R ω)) := by
      symm
      exact lintegral_map' hG.aemeasurable hpair
    _ = _ := by rw [hmap']
end LISPowerLaw.Proofs.BridgeDecomp

end
