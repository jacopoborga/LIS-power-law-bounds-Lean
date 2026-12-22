module

public import LISPowerLaw.Proofs.BridgeDecomp.CyclicShift
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSided
public import LISPowerLaw.Proofs.Brownian.VervaatContinuous
public import LISPowerLaw.Proofs.TagBranching.CellGeometry

/-! The reflected argmin tag records the bridge's minimum depth. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

open LISPowerLaw

/-- Evaluating the Vervaat path at the reflected first argmin returns the bridge's drop from
its endpoint to its minimum. -/
theorem vervaat_reflectedArgmin_eq_endpoint_drop {f : C(I, ℝ)}
    (hend : f 0 = f 1) :
    vervaat f (unitInterval.symm (firstArgmin f)) = f 1 - f (firstArgmin f) := by
  rw [vervaat]
  have harg : (firstArgmin f : ℝ) +
      (unitInterval.symm (firstArgmin f) : ℝ) = 1 := by
    rw [unitInterval.coe_symm_eq]
    ring
  rw [harg, Int.fract_one]
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
    rw [Set.projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
    rfl
  rw [hproj]
  linarith [hend]

/-- The tag is alive at height `h` precisely when the bridge's endpoint-to-minimum drop
exceeds `h`. -/
theorem reflectedArgmin_alive_iff_endpoint_drop {f : C(I, ℝ)}
    (hend : f 0 = f 1) (h : ℝ) :
    h < vervaat f (unitInterval.symm (firstArgmin f)) ↔
      h < f 1 - f (firstArgmin f) := by
  rw [vervaat_reflectedArgmin_eq_endpoint_drop hend]

/-- Under the Vervaat rotation, excursion heights are bridge heights measured above the
minimum, with the cyclic point giving the original bridge time. -/
theorem vervaat_eval_eq_cyclicPoint_sub {f : C(I, ℝ)}
    (hend : f 0 = f 1) (u : I) :
    vervaat f u = f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (firstArgmin f) u) -
      f (firstArgmin f) := by
  rw [LISPowerLaw.Proofs.BridgeDecomp.vervaat_eq_cyclicShift_firstArgmin,
    LISPowerLaw.Proofs.BridgeDecomp.cyclicShift_eq_cyclicPoint_eval hend]

/-- The strict superlevel set of a Vervaat path is the cyclic translate of the bridge
superlevel set at the corresponding level above its minimum. -/
theorem vervaat_superlevel_iff_cyclicPoint {f : C(I, ℝ)}
    (hend : f 0 = f 1) (h : ℝ) (t : I) :
    h < vervaat f t ↔ h + f (firstArgmin f) <
      f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (firstArgmin f) t) := by
  rw [vervaat_eval_eq_cyclicPoint_sub hend]
  constructor <;> intro ht <;> linarith
/-- A bridge superlevel arc with boundary points at or below the barrier is exactly the
corresponding Vervaat tagged cell. -/
theorem vervaatCell_eq_Ioo_of_bridgeArc {f : C(I, ℝ)}
    (hend : f 0 = f 1) (h : ℝ) (a b : I)
    (htag : unitInterval.symm (firstArgmin f) ∈ Set.Ioo a b)
    (harc : ∀ v ∈ Set.Ioo a b,
      v ∈ Set.Ioo (0 : I) 1 ∧ h + f (firstArgmin f) <
        f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (firstArgmin f) v))
    (ha : ¬ (a ∈ Set.Ioo (0 : I) 1 ∧ h + f (firstArgmin f) <
      f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (firstArgmin f) a)))
    (hb : ¬ (b ∈ Set.Ioo (0 : I) 1 ∧ h + f (firstArgmin f) <
      f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (firstArgmin f) b))):
    cellOf (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h = Set.Ioo a b := by
  apply cellOf_eq_Ioo_of_interval htag
  · intro v hv
    rcases harc v hv with ⟨hvInterior, hvLevel⟩
    exact ⟨hvInterior, (vervaat_superlevel_iff_cyclicPoint hend h v).mpr hvLevel⟩
  · intro haF
    exact ha ⟨haF.1, (vervaat_superlevel_iff_cyclicPoint hend h a).mp haF.2⟩
  · intro hbF
    exact hb ⟨hbF.1, (vervaat_superlevel_iff_cyclicPoint hend h b).mp hbF.2⟩
/-- The bridge stays strictly above the barrier strictly before its first hit. -/
theorem bridge_above_before_fwdHit {f : C(I, ℝ)} {y : ℝ} {t : I}
    (ht : t < LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y) :
    -y < f t := by
  apply lt_of_not_ge
  intro hle
  exact not_le_of_gt ht (LISPowerLaw.Proofs.BridgeDecomp.fwdHit_le_of_mem hle)

/-- The bridge stays strictly above the barrier strictly after its last hit. -/
theorem bridge_above_after_bwdHit {f : C(I, ℝ)} {y : ℝ} {t : I}
    (ht : LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y < t) :
    -y < f t := by
  apply lt_of_not_ge
  intro hle
  exact not_lt_of_ge (LISPowerLaw.Proofs.BridgeDecomp.le_bwdHit_of_mem hle) ht

/-- Before the cyclic seam, the bridge cyclic point is the ordinary sum of the two times. -/
theorem bridgeCyclicPoint_eq_add {s t : I} (hst : (s : ℝ) + t < 1) :
    LISPowerLaw.Proofs.BridgeLaw.cyclicPoint s t =
      ⟨(s : ℝ) + t, by constructor <;> linarith [s.2.1, t.2.1, s.2.2, t.2.2]⟩ := by
  apply Subtype.ext
  simp [LISPowerLaw.Proofs.BridgeLaw.cyclicPoint,
    LISPowerLaw.Proofs.BridgeLaw.cyclicRepresentative, hst]

/-- After the cyclic seam, the bridge cyclic point is the sum of the times minus one. -/
theorem bridgeCyclicPoint_eq_sub_one {s t : I} (hst : 1 ≤ (s : ℝ) + t) :
    LISPowerLaw.Proofs.BridgeLaw.cyclicPoint s t =
      ⟨(s : ℝ) + t - 1, by constructor <;> nlinarith [s.2.1, t.2.1, s.2.2, t.2.2]⟩ := by
  apply Subtype.ext
  simp [LISPowerLaw.Proofs.BridgeLaw.cyclicPoint,
    LISPowerLaw.Proofs.BridgeLaw.cyclicRepresentative, not_lt_of_ge hst]

/-- For a barrier strictly above the bridge minimum, the Vervaat cell at the reflected argmin
is the interval between the last hit on the left of the seam and the first hit on its right. -/
theorem vervaatCell_eq_Ioo_fwdBwdHits {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ))
    (hsτ : (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y)
    (ht1 : (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) < 1) :
    ∃ a b : I,
      cellOf (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h = Set.Ioo a b ∧
      (a : ℝ) = (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) - firstArgmin f ∧
      (b : ℝ) = 1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) - firstArgmin f := by
  let τ : I := firstArgmin f
  let s : I := LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y
  let t : I := LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y
  have hHit : {x : I | f x ≤ -y}.Nonempty := ⟨τ, hmin.le⟩
  have hslevel := LISPowerLaw.Proofs.BridgeDecomp.fwdHit_eq_level hHit hstart
  have htlevel := LISPowerLaw.Proofs.BridgeDecomp.bwdHit_eq_level hHit hendLevel
  let a : I := ⟨(t : ℝ) - τ, by
    constructor <;> dsimp [t, τ] <;> nlinarith [hs0, hsτ, hτt, ht1, t.2.1, t.2.2]⟩
  let b : I := ⟨1 + (s : ℝ) - τ, by
    constructor <;> dsimp [s, τ] <;> nlinarith [hs0, hsτ, hτt, ht1, s.2.1, s.2.2]⟩
  have htag : unitInterval.symm τ ∈ Set.Ioo a b := by
    rw [Set.mem_Ioo]
    constructor
    · change (t : ℝ) - τ < 1 - τ
      nlinarith [ht1]
    · change 1 - τ < 1 + (s : ℝ) - τ
      nlinarith [hs0]
  have harc : ∀ v ∈ Set.Ioo a b,
      v ∈ Set.Ioo (0 : I) 1 ∧ h + f τ <
        f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ v) := by
    intro v hv
    rw [Set.mem_Ioo] at hv
    have hvlo : (t : ℝ) - τ < (v : ℝ) := by
      have hvlo' : (a : ℝ) < (v : ℝ) := by exact_mod_cast hv.1
      simpa [a] using hvlo'
    have hvhi : (v : ℝ) < 1 + (s : ℝ) - τ := by
      have hvhi' : (v : ℝ) < (b : ℝ) := by exact_mod_cast hv.2
      simpa [b] using hvhi'
    have hτt' : (τ : ℝ) < (t : ℝ) := by simpa [τ, t] using hτt
    have hsτ' : (s : ℝ) < (τ : ℝ) := by simpa [s, τ] using hsτ
    have hvInterior : v ∈ Set.Ioo (0 : I) 1 := by
      rw [Set.mem_Ioo]
      constructor
      · change 0 < (v : ℝ)
        nlinarith [hτt']
      · change (v : ℝ) < 1
        nlinarith [hsτ']
    have hU : (unitInterval.symm τ : ℝ) = 1 - τ := unitInterval.coe_symm_eq τ
    by_cases hvU : v < unitInterval.symm τ
    · have hvUreal : (v : ℝ) < (unitInterval.symm τ : ℝ) := by exact_mod_cast hvU
      have hsum : (τ : ℝ) + v < 1 := by nlinarith [hvUreal, hU]
      have htime : LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ v =
          ⟨(τ : ℝ) + v, by constructor <;> nlinarith [τ.2.1, v.2.1]⟩ :=
        @bridgeCyclicPoint_eq_add τ v hsum
      have hafter : t < LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ v := by
        rw [htime]
        have hafterR : (t : ℝ) < (τ : ℝ) + v := by nlinarith [hvlo]
        exact_mod_cast hafterR
      have hgt := bridge_above_after_bwdHit (f := f) (y := y) hafter
      refine ⟨hvInterior, ?_⟩
      rw [hlevel]
      exact hgt
    · by_cases hvEq : v = unitInterval.symm τ
      · subst v
        have htime : LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ
            (unitInterval.symm τ) = 0 := by
          apply Subtype.ext
          simp [LISPowerLaw.Proofs.BridgeLaw.cyclicPoint,
            LISPowerLaw.Proofs.BridgeLaw.cyclicRepresentative]
        refine ⟨hvInterior, ?_⟩
        rw [hlevel, htime]
        exact hstart
      · have hvU' : unitInterval.symm τ < v :=
          lt_of_le_of_ne (le_of_not_gt hvU) (Ne.symm hvEq)
        have hvU'real : (unitInterval.symm τ : ℝ) < (v : ℝ) := by exact_mod_cast hvU'
        have hsum : 1 ≤ (τ : ℝ) + v := by nlinarith [hvU'real, hU]
        have htime : LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ v =
            ⟨(τ : ℝ) + v - 1, by constructor <;> nlinarith [τ.2.1, v.2.1, τ.2.2, v.2.2]⟩ :=
          @bridgeCyclicPoint_eq_sub_one τ v hsum
        have hbefore : LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ v < s := by
          rw [htime]
          have hbeforeR : (τ : ℝ) + v - 1 < (s : ℝ) := by nlinarith [hvhi]
          exact_mod_cast hbeforeR
        have hgt := bridge_above_before_fwdHit (f := f) (y := y) hbefore
        refine ⟨hvInterior, ?_⟩
        rw [hlevel]
        exact hgt
  have hca : LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ a = t := by
    apply Subtype.ext
    have hsum : (τ : ℝ) + a < 1 := by dsimp [a]; nlinarith [ht1]
    rw [@bridgeCyclicPoint_eq_add τ a hsum]
    change (τ : ℝ) + (a : ℝ) = (t : ℝ)
    dsimp [a]
    ring
  have hcb : LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ b = s := by
    apply Subtype.ext
    have hsum : 1 ≤ (τ : ℝ) + b := by dsimp [b]; nlinarith [hs0]
    rw [@bridgeCyclicPoint_eq_sub_one τ b hsum]
    change (τ : ℝ) + (b : ℝ) - 1 = (s : ℝ)
    dsimp [b]
    ring
  have ha : ¬ (a ∈ Set.Ioo (0 : I) 1 ∧ h + f τ <
      f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ a)) := by
    rintro ⟨_, hlt⟩
    have htlevel' : f t = -y := by simpa [t] using htlevel
    rw [hlevel, hca, htlevel'] at hlt
    exact (lt_irrefl _ hlt)
  have hb : ¬ (b ∈ Set.Ioo (0 : I) 1 ∧ h + f τ <
      f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint τ b)) := by
    rintro ⟨_, hlt⟩
    have hslevel' : f s = -y := by simpa [s] using hslevel
    rw [hlevel, hcb, hslevel'] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · exact vervaatCell_eq_Ioo_of_bridgeArc hend h a b htag harc ha hb
  · rfl
  · rfl

/-- The actual infimum and supremum of the Vervaat cell are the shifted last and first
bridge hit times. -/
theorem vervaatCell_endpoints_fwdBwdHits {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ))
    (hsτ : (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y)
    (ht1 : (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) < 1) :
    cellLo (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h =
          (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) - firstArgmin f ∧
      cellHi (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h =
          1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) - firstArgmin f := by
  obtain ⟨a, b, hcell, ha, hb⟩ :=
    vervaatCell_eq_Ioo_fwdBwdHits hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  have habR : (a : ℝ) < (b : ℝ) := by
    rw [ha, hb]
    nlinarith [hs0, ht1]
  have hab : a < b := by exact_mod_cast habR
  obtain ⟨hlo, hhi⟩ := cellEndpoints_eq_of_eq_Ioo hab hcell
  exact ⟨by simpa [ha] using hlo, by simpa [hb] using hhi⟩

/-- The tag's affine coordinate in its Vervaat cell is the fraction of the two-sided bridge
arc lying before the cyclic seam. -/
theorem vervaatCell_tag_eq_hitSplit {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ))
    (hsτ : (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y)
    (ht1 : (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) < 1) :
    childTag (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h =
        ⟨(1 - (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ)) /
          (1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) -
            (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ)), by
          constructor
          · apply div_nonneg (sub_nonneg.mpr (le_of_lt ht1))
            linarith [hs0]
          · apply (div_le_one (by nlinarith [hs0, ht1])).2
            nlinarith [hs0]⟩ := by
  obtain ⟨hlo, hhi⟩ := vervaatCell_endpoints_fwdBwdHits
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  let τ : I := firstArgmin f
  have hτint : τ ∈ Set.Ioo (0 : I) 1 := by
    rw [Set.mem_Ioo]
    constructor
    · exact_mod_cast (lt_trans hs0 (by simpa [τ] using hsτ))
    · exact_mod_cast (lt_trans (by simpa [τ] using hτt) ht1)
  have htag : unitInterval.symm τ ∈ Set.Ioo (0 : I) 1 := by
    rw [Set.mem_Ioo]
    constructor
    · change 0 < (unitInterval.symm τ : ℝ)
      rw [unitInterval.coe_symm_eq]
      exact sub_pos.mpr hτint.2
    · change (unitInterval.symm τ : ℝ) < 1
      rw [unitInterval.coe_symm_eq]
      linarith [hτint.1]
  have hdrop : h < f 1 - f (firstArgmin f) := by
    rw [← hend]
    linarith [hlevel, hstart]
  let V : C(I, ℝ) :=
    ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  have htagAlive : h < vervaat f (unitInterval.symm (firstArgmin f)) :=
    (reflectedArgmin_alive_iff_endpoint_drop hend h).2 hdrop
  have htagAliveV : h < V (unitInterval.symm τ) := by simpa [V, τ] using htagAlive
  have hrescaled := childTag_eq_rescaledCoord_of_superlevel
    (e := V) (t := unitInterval.symm τ) (h := h) htag htagAliveV
  apply Subtype.ext
  change (childTag V (unitInterval.symm τ) h : ℝ) = _
  rw [hrescaled, hlo, hhi, unitInterval.coe_symm_eq]
  field_simp
  ring

/-- The child path is the bridge path on the cyclic hit interval, translated by the barrier
and divided by the square root of the interval length. -/
theorem vervaatCell_childPath_eq_cyclicBridge {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ))
    (hsτ : (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y)
    (ht1 : (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) < 1) (u : I) :
    childPath
      (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h u =
      ((f
        (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint (firstArgmin f)
          (Set.projIcc 0 1 zero_le_one
            (((1 - (u : ℝ)) * ((LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) -
                firstArgmin f)) +
              ((u : ℝ) * (1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) -
                firstArgmin f))))) + y) /
        Real.sqrt (1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) -
          (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ))) := by
  obtain ⟨hlo, hhi⟩ := vervaatCell_endpoints_fwdBwdHits
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  let V : C(I, ℝ) :=
    ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  let x : I := Set.projIcc 0 1 zero_le_one
    ((1 - (u : ℝ)) * ((LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) -
        firstArgmin f) +
      (u : ℝ) * (1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) -
        firstArgmin f))
  have hchild : childPath V (unitInterval.symm (firstArgmin f)) h u =
      (V x - h) / Real.sqrt
        (cellHi V (unitInterval.symm (firstArgmin f)) h -
          cellLo V (unitInterval.symm (firstArgmin f)) h) := by
    simp only [childPath, V, x]
    rw [hlo, hhi]
  change childPath V (unitInterval.symm (firstArgmin f)) h u = _
  rw [hchild]
  have hxval := vervaat_eval_eq_cyclicPoint_sub hend x
  change (vervaat f x - h) /
      Real.sqrt (cellHi V (unitInterval.symm (firstArgmin f)) h -
        cellLo V (unitInterval.symm (firstArgmin f)) h) = _
  rw [hlo, hhi, hxval]
  have hden : (1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) -
      firstArgmin f) - ((LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) -
        firstArgmin f) = 1 + (LISPowerLaw.Proofs.BridgeDecomp.fwdHit f y : ℝ) -
          (LISPowerLaw.Proofs.BridgeDecomp.bwdHit f y : ℝ) := by ring
  rw [hden]
  congr 1
  linarith [hlevel]

end LISPowerLaw.Proofs.TagBranching

end
