module

public import LISPowerLaw.Proofs.BridgeDecomp.Defs
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity
public import LISPowerLaw.Proofs.LawTransfer.ExcursionLaw

/-! Gaussian structure of cyclically shifted Brownian bridges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

open LISPowerLaw

/-- The Vervaat transform is the cyclic shift at the first argmin. -/
theorem vervaat_eq_cyclicShift_firstArgmin (f : C(I, ℝ)) :
    vervaat f = cyclicShift f (firstArgmin f) := rfl

/-- The first argmin attains the global minimum of a continuous path. -/
theorem firstArgmin_spec (f : C(I, ℝ)) (t : I) :
    f (firstArgmin f) ≤ f t := by
  let S : Set I := {s | ∀ u : I, f s ≤ f u}
  have hclosed : IsClosed S := by
    rw [show S = ⋂ u : I, {s : I | f s ≤ f u} by ext s; simp [S]]
    exact isClosed_iInter fun u => isClosed_le f.continuous continuous_const
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set I).Nonempty) f.continuous.continuousOn
  have hne : S.Nonempty := ⟨m, fun u => hm (Set.mem_univ u)⟩
  have hs : sInf S ∈ S := hclosed.csInf_mem hne (OrderBot.bddBelow _) 
  exact hs t
/-- If the endpoints agree, the Vervaat transform starts at zero. -/
theorem vervaat_zero_of_endpoints_eq {f : C(I, ℝ)} (hend : f 0 = f 1) :
    vervaat f 0 = 0 := by
  rw [vervaat]
  norm_num
  by_cases hτ : (firstArgmin f : ℝ) < 1
  · have hfract : Int.fract (firstArgmin f : ℝ) = firstArgmin f :=
      Int.fract_eq_self.mpr ⟨(firstArgmin f).2.1, hτ⟩
    rw [hfract]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (firstArgmin f : ℝ) =
        firstArgmin f := by
      exact Set.projIcc_of_mem zero_le_one (firstArgmin f).property
    rw [hproj]
    simp
  · have hτeq : firstArgmin f = 1 := by
      apply Subtype.ext
      apply le_antisymm (firstArgmin f).2.2
      exact le_of_not_gt hτ
    rw [hτeq]
    have hfract : Int.fract ((1 : I) : ℝ) = 0 := by
      exact_mod_cast Int.fract_one
    rw [hfract]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
      rw [Set.projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
      rfl
    rw [hproj]
    change f 0 - f 1 = 0
    exact sub_eq_zero.mpr hend
/-- The time which rotates a point back across a cyclic cut. -/
noncomputable def inverseRotateUnitInterval (v m : I) : I :=
  Set.projIcc 0 1 zero_le_one (Int.fract ((m : ℝ) - (v : ℝ)))

/-- Rotating the inverse-rotated interior point returns the original point. -/
theorem rotateUnitInterval_inverseRotateUnitInterval {v m : I}
    (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) :
    LISPowerLaw.Proofs.Regularity.rotateUnitInterval v
      (inverseRotateUnitInterval v m) = m := by
  let s := inverseRotateUnitInterval v m
  have hsval : (s : ℝ) = Int.fract ((m : ℝ) - (v : ℝ)) := by
    dsimp [s, inverseRotateUnitInterval]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hdiff : (v : ℝ) + (s : ℝ) - (m : ℝ) =
      ((-⌊(m : ℝ) - (v : ℝ)⌋ : ℤ) : ℝ) := by
    rw [hsval]
    have hfloor := Int.fract_add_floor ((m : ℝ) - (v : ℝ))
    rw [Int.cast_neg]
    linarith
  have hfract : Int.fract ((v : ℝ) + (s : ℝ)) = m := by
    have h := (Int.fract_eq_fract).2 ⟨-⌊(m : ℝ) - (v : ℝ)⌋, hdiff⟩
    rw [Int.fract_eq_self.mpr ⟨hm0.le, hm1⟩] at h
    exact h
  have hproj : (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v s : ℝ) =
      Int.fract ((v : ℝ) + (s : ℝ)) := by
    dsimp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  apply Subtype.ext
  rw [hproj, hfract]

/-- The inverse rotation is the rotation by the reflected cut. -/
theorem inverseRotateUnitInterval_eq_rotate_symm {v m : I} :
    inverseRotateUnitInterval v m =
      LISPowerLaw.Proofs.Regularity.rotateUnitInterval m (unitInterval.symm v) := by
  have hproj (x : ℝ) :
      (Set.projIcc 0 1 zero_le_one (Int.fract x) : I) =
        ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩ := by
    exact Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hfract : Int.fract ((m : ℝ) - (v : ℝ)) =
      Int.fract ((m : ℝ) + (unitInterval.symm v : ℝ)) := by
    rw [unitInterval.coe_symm_eq]
    calc
      Int.fract ((m : ℝ) - (v : ℝ)) =
          Int.fract ((m : ℝ) - (v : ℝ) + 1) := (Int.fract_add_one _).symm
      _ = Int.fract ((m : ℝ) + (1 - (v : ℝ))) := by congr 1; ring
  have hleft : (inverseRotateUnitInterval v m : ℝ) =
      Int.fract ((m : ℝ) - (v : ℝ)) := by
    dsimp [inverseRotateUnitInterval]
    exact congrArg Subtype.val (hproj ((m : ℝ) - (v : ℝ)))
  have hright : (LISPowerLaw.Proofs.Regularity.rotateUnitInterval m
      (unitInterval.symm v) : ℝ) = Int.fract ((m : ℝ) + (unitInterval.symm v : ℝ)) := by
    dsimp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
    exact congrArg Subtype.val (hproj ((m : ℝ) + (unitInterval.symm v : ℝ)))
  apply Subtype.ext
  exact hleft.trans (hfract.trans hright.symm)

/-- Away from the endpoint representative, a cyclicly shifted interior point has a unique
inverse rotation. -/
theorem inverseRotateUnitInterval_eq_of_rotate_eq {v m t : I}
    (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) (ht1 : (t : ℝ) < 1)
    (hrot : LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t = m) :
    t = inverseRotateUnitInterval v m := by
  have hrotval : Int.fract ((v : ℝ) + (t : ℝ)) = (m : ℝ) := by
    have h := congrArg Subtype.val hrot
    dsimp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval] at h
    rw [Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩] at h
    exact h
  have hmfract : Int.fract (m : ℝ) = (m : ℝ) :=
    Int.fract_eq_self.mpr ⟨hm0.le, hm1⟩
  have hfract := (Int.fract_eq_fract).mp (hrotval.trans hmfract.symm)
  obtain ⟨z, hz⟩ := hfract
  have hsame : Int.fract ((m : ℝ) - (v : ℝ)) = Int.fract (t : ℝ) := by
    apply (Int.fract_eq_fract).2
    refine ⟨-z, ?_⟩
    rw [Int.cast_neg]
    linarith
  have htfract : Int.fract (t : ℝ) = (t : ℝ) :=
    Int.fract_eq_self.mpr ⟨t.property.1, ht1⟩
  have hinv : (inverseRotateUnitInterval v m : ℝ) =
      Int.fract ((m : ℝ) - (v : ℝ)) := by
    dsimp [inverseRotateUnitInterval]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  apply Subtype.ext
  calc
    (t : ℝ) = Int.fract (t : ℝ) := htfract.symm
    _ = Int.fract ((m : ℝ) - (v : ℝ)) := hsame.symm
    _ = (inverseRotateUnitInterval v m : ℝ) := hinv.symm

/-- Successive unit-interval rotations add their cut parameters modulo one. -/
theorem rotateUnitInterval_compose (v s t : I) :
    LISPowerLaw.Proofs.Regularity.rotateUnitInterval
        (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v s) t =
      LISPowerLaw.Proofs.Regularity.rotateUnitInterval v
        (LISPowerLaw.Proofs.Regularity.rotateUnitInterval s t) := by
  have hrot (a b : I) :
      (LISPowerLaw.Proofs.Regularity.rotateUnitInterval a b : ℝ) =
        Int.fract ((a : ℝ) + (b : ℝ)) := by
    dsimp [LISPowerLaw.Proofs.Regularity.rotateUnitInterval]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  apply Subtype.ext
  calc
    (LISPowerLaw.Proofs.Regularity.rotateUnitInterval
        (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v s) t : ℝ) =
        Int.fract ((v : ℝ) + (s : ℝ) + (t : ℝ)) := by
      rw [hrot (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v s) t,
        hrot v s, Int.fract_fract_add]
    _ = Int.fract ((v : ℝ) + ((s : ℝ) + (t : ℝ))) := by congr 1; ring
    _ = (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v
        (LISPowerLaw.Proofs.Regularity.rotateUnitInterval s t) : ℝ) := by
      rw [hrot v (LISPowerLaw.Proofs.Regularity.rotateUnitInterval s t), hrot s t,
        Int.fract_add_fract]

/-- A continuous Brownian-bridge cyclic shift has the inverse-rotated first argmin. -/
noncomputable def cyclicShiftContinuous (f : C(I, ℝ)) (hend : f 0 = f 1) (v : I) :
    C(I, ℝ) := ⟨fun t => f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) - f v,
      LISPowerLaw.Proofs.BridgeLaw.continuous_cyclicShiftPath f hend v⟩

theorem cyclicShiftContinuous_apply (f : C(I, ℝ)) (hend : f 0 = f 1) (v t : I) :
    cyclicShiftContinuous f hend v t = cyclicShift f v t := by
  exact (cyclicShift_eq_cyclicPoint_eval hend v t).symm

/-- If the path has an interior unique minimum, shifting its origin moves the first argmin by the
inverse cyclic rotation. -/
theorem firstArgmin_cyclicShiftContinuous_eq {f : C(I, ℝ)} (hend : f 0 = f 1)
    (hm0 : 0 < (firstArgmin f : ℝ)) (hm1 : (firstArgmin f : ℝ) < 1)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f) (v : I) :
    firstArgmin (cyclicShiftContinuous f hend v) =
      inverseRotateUnitInterval v (firstArgmin f) := by
  let m : I := firstArgmin f
  let s : I := inverseRotateUnitInterval v m
  let F : C(I, ℝ) := cyclicShiftContinuous f hend v
  have hrotS : LISPowerLaw.Proofs.Regularity.rotateUnitInterval v s = m :=
    rotateUnitInterval_inverseRotateUnitInterval hm0 hm1
  have hFval (t : I) : F t =
      f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t) - f v := by
    dsimp [F]
    rw [cyclicShiftContinuous_apply, cyclicShift_eq_cyclicPoint_eval hend v t,
      LISPowerLaw.Proofs.BridgeLaw.cyclicPoint_eval_eq_rotate hend v t]
  have hmin (t : I) : F s ≤ F t := by
    rw [hFval s, hFval t, hrotS]
    exact sub_le_sub_right (firstArgmin_spec f _) (f v)
  let M : Set I := {t | ∀ u : I, F t ≤ F u}
  have hsM : s ∈ M := hmin
  have hsLower : ∀ t ∈ M, s ≤ t := by
    intro t ht
    have hEq : F t = F s := le_antisymm (ht s) (hmin t)
    have hpathEq : f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t) = f m := by
      have := congrArg (fun x : ℝ => x + f v) hEq
      simpa [hFval, hrotS, m] using this
    have hpoint : LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t = m :=
      hunique _ (fun u => by rw [hpathEq]; exact firstArgmin_spec f u)
    by_cases ht1 : (t : ℝ) < 1
    · have hteq : t = s := inverseRotateUnitInterval_eq_of_rotate_eq hm0 hm1 ht1 hpoint
      exact le_of_eq hteq.symm
    · have htEq : t = 1 := by
        apply Subtype.ext
        exact le_antisymm t.property.2 (le_of_not_gt ht1)
      rw [htEq]
      have hslt : (s : ℝ) < 1 := by
        change (inverseRotateUnitInterval v m : ℝ) < 1
        dsimp [inverseRotateUnitInterval]
        rw [Set.projIcc_of_mem zero_le_one
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
        exact Int.fract_lt_one ((m : ℝ) - (v : ℝ))
      exact le_of_lt hslt
  unfold LISPowerLaw.firstArgmin
  change sInf M = s
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hsM
  · exact le_csInf ⟨s, hsM⟩ hsLower

/-- Recutting a bridge before applying the Vervaat transform leaves the transformed path
unchanged, provided its minimum is unique and interior. -/
theorem vervaat_cyclicShiftContinuous_eq {f : C(I, ℝ)} (hend : f 0 = f 1)
    (hm0 : 0 < (firstArgmin f : ℝ)) (hm1 : (firstArgmin f : ℝ) < 1)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f) (v : I) :
    vervaat (cyclicShiftContinuous f hend v) = vervaat f := by
  let m : I := firstArgmin f
  let s : I := inverseRotateUnitInterval v m
  let F : C(I, ℝ) := cyclicShiftContinuous f hend v
  have hrotS : LISPowerLaw.Proofs.Regularity.rotateUnitInterval v s = m := by
    exact rotateUnitInterval_inverseRotateUnitInterval hm0 hm1
  have hmin : firstArgmin F = s := by
    dsimp [F, s, m]
    exact firstArgmin_cyclicShiftContinuous_eq hend hm0 hm1 hunique v
  have hFval (t : I) : F t = f (LISPowerLaw.Proofs.Regularity.rotateUnitInterval v t) - f v := by
    dsimp [F]
    rw [cyclicShiftContinuous_apply, cyclicShift_eq_cyclicPoint_eval hend v t,
      LISPowerLaw.Proofs.BridgeLaw.cyclicPoint_eval_eq_rotate hend v t]
  funext t
  have hVervaat (g : C(I, ℝ)) :
      vervaat g t = g (LISPowerLaw.Proofs.Regularity.rotateUnitInterval
        (firstArgmin g) t) - g (firstArgmin g) := rfl
  rw [hVervaat, hVervaat, hmin]
  rw [hFval (LISPowerLaw.Proofs.Regularity.rotateUnitInterval s t), hFval s, hrotS]
  have hcompose := rotateUnitInterval_compose v s t
  rw [← hcompose]
  rw [hrotS]
  simp only [m]
  ring

/-- Almost surely, the Brownian bridge has a unique global minimizer in the open interval. -/
theorem ae_bridgePath_firstArgmin_unique_interior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P,
      (0 < (firstArgmin (bridgePath W hcont ω) : ℝ) ∧
        (firstArgmin (bridgePath W hcont ω) : ℝ) < 1) ∧
      ∀ s : I, (∀ u : I, bridgePath W hcont ω s ≤ bridgePath W hcont ω u) →
        s = firstArgmin (bridgePath W hcont ω) := by
  filter_upwards [
    LISPowerLaw.Proofs.Regularity.ae_brownianBridge_distinct_local_min_values hW hcont,
    LISPowerLaw.Proofs.Regularity.ae_brownianBridge_zero_not_localMin hW hcont,
    LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
    with ω hdistinct hzero hend
  exact LISPowerLaw.Proofs.ExcursionRegularity.bridge_global_min_unique_interior
    (bridgePath W hcont ω) hdistinct hzero hend

/-- For a fixed shift, the packet's cyclically shifted bridge is a Gaussian process. -/
theorem isGaussianProcess_cyclicShift_bridge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (v : I) :
    IsGaussianProcess
      (fun t : I => fun ω => cyclicShift (bridgePath W hcont ω) v t) P := by
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  have hB : IsGaussianProcess B P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hshift : IsGaussianProcess
      (fun t ω => bridgePath W hcont ω
        (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) -
          bridgePath W hcont ω v) P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_subtractedReindex hB
      (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v) v
  apply hshift.congr
  intro t
  filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
    with ω hend
  exact (cyclicShift_eq_cyclicPoint_eval hend v t).symm

/-- Every coordinate of a fixed cyclic shift of the bridge is centered. -/
theorem integral_cyclicShift_bridge_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (v t : I) :
    ∫ ω, cyclicShift (bridgePath W hcont ω) v t ∂P = 0 := by
  have hEq : (fun ω => cyclicShift (bridgePath W hcont ω) v t) =ᵐ[P]
      (fun ω => bridgePath W hcont ω
        (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) - bridgePath W hcont ω v) := by
    filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
      with ω hend
    exact cyclicShift_eq_cyclicPoint_eval hend v t
  calc
    ∫ ω, cyclicShift (bridgePath W hcont ω) v t ∂P =
        ∫ ω, bridgePath W hcont ω
          (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) - bridgePath W hcont ω v ∂P :=
      integral_congr_ae hEq
    _ = 0 := LISPowerLaw.Proofs.BridgeLaw.integral_cyclicShift_bridge_eq_zero
      hW hcont v t

/-- The covariance kernel of a fixed cyclic shift is the Brownian bridge kernel. -/
theorem covariance_cyclicShift_bridge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (v s t : I) :
    cov[(fun ω => cyclicShift (bridgePath W hcont ω) v s),
      (fun ω => cyclicShift (bridgePath W hcont ω) v t); P] =
        min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) := by
  let X : I → Ω → ℝ := fun u ω => cyclicShift (bridgePath W hcont ω) v u
  let Y : I → Ω → ℝ := fun u ω =>
    bridgePath W hcont ω (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v u) -
      bridgePath W hcont ω v
  have hX : IsGaussianProcess X P := isGaussianProcess_cyclicShift_bridge hW hcont v
  have hY : IsGaussianProcess Y P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_subtractedReindex
      (LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont)
      (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v) v
  have hEqS : X s =ᵐ[P] Y s := by
    filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
      with ω hend
    exact cyclicShift_eq_cyclicPoint_eval hend v s
  have hEqT : X t =ᵐ[P] Y t := by
    filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
      with ω hend
    exact cyclicShift_eq_cyclicPoint_eval hend v t
  have hEqProd : (fun ω => X s ω * X t ω) =ᵐ[P]
      (fun ω => Y s ω * Y t ω) := hEqS.mul hEqT
  have hmeanS : ∫ ω, X s ω ∂P = ∫ ω, Y s ω ∂P := integral_congr_ae hEqS
  have hmeanT : ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P := integral_congr_ae hEqT
  have hprod : ∫ ω, X s ω * X t ω ∂P = ∫ ω, Y s ω * Y t ω ∂P :=
    integral_congr_ae hEqProd
  change (∫ ω, (X s * X t) ω ∂P) = (∫ ω, (Y s * Y t) ω ∂P) at hprod
  have hmemX (u : I) : MemLp (X u) 2 P := (hX.hasGaussianLaw_eval u).memLp_two
  have hmemY (u : I) : MemLp (Y u) 2 P := (hY.hasGaussianLaw_eval u).memLp_two
  calc
    cov[X s, X t; P] = P[X s * X t] - P[X s] * P[X t] :=
      covariance_eq_sub (hmemX s) (hmemX t)
    _ = P[Y s * Y t] - P[Y s] * P[Y t] := by rw [hprod, hmeanS, hmeanT]
    _ = cov[Y s, Y t; P] := (covariance_eq_sub (hmemY s) (hmemY t)).symm
    _ = min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ) :=
      LISPowerLaw.Proofs.BridgeLaw.covariance_cyclicShift_bridge hW hcont v s t
/-- The finite dimensional distributions of a fixed cyclic shift agree with those of the
unshifted bridge. -/
theorem finiteDim_map_cyclicShift_bridge_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (v : I) (J : Finset I) :
    P.map (fun ω => J.restrict (fun t => cyclicShift (bridgePath W hcont ω) v t)) =
      P.map (fun ω => J.restrict (fun t => bridgePath W hcont ω t)) := by
  let X : I → Ω → ℝ := fun t ω => cyclicShift (bridgePath W hcont ω) v t
  let Y : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  have hX : IsGaussianProcess X P := isGaussianProcess_cyclicShift_bridge hW hcont v
  have hY : IsGaussianProcess Y P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hXJ : HasGaussianLaw (fun ω => J.restrict (X · ω)) P := hX.hasGaussianLaw J
  have hYJ : HasGaussianLaw (fun ω => J.restrict (Y · ω)) P := hY.hasGaussianLaw J
  apply (MeasurableEquiv.toLp 2 (↑J → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  rw [AEMeasurable.map_map_of_aemeasurable
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ)).symm.continuous.measurable.aemeasurable
      hXJ.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ)).symm.continuous.measurable.aemeasurable
      hYJ.aemeasurable]
  let LX : Ω → EuclideanSpace ℝ J := fun ω => WithLp.toLp 2 (J.restrict (X · ω))
  let LY : Ω → EuclideanSpace ℝ J := fun ω => WithLp.toLp 2 (J.restrict (Y · ω))
  have hLX : HasGaussianLaw LX P := by
    exact hXJ.map_of_measurable
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ) |>.symm.toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ) |>.symm.continuous.measurable)
  have hLY : HasGaussianLaw LY P := by
    exact hYJ.map_of_measurable
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ) |>.symm.toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ) |>.symm.continuous.measurable)
  have hLXgauss : IsGaussian
      (P.map (fun ω => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ)).symm
        (J.restrict (X · ω)))) := by
    simpa [LX, Function.comp_def] using hLX.isGaussian_map
  have hLYgauss : IsGaussian
      (P.map (fun ω => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↑J => ℝ)).symm
        (J.restrict (Y · ω)))) := by
    simpa [LY, Function.comp_def] using hLY.isGaussian_map
  refine @IsGaussian.ext (EuclideanSpace ℝ J) _ _ _ _ _ (P.map LX) _ (P.map LY)
    hLXgauss hLYgauss ?_ ?_
  · rw [integral_map hLX.aemeasurable aestronglyMeasurable_id,
      integral_map hLY.aemeasurable aestronglyMeasurable_id]
    apply PiLp.ext
    intro i
    rw [eval_integral_piLp]
    · rw [eval_integral_piLp]
      · change ∫ ω, X i ω ∂P = ∫ ω, Y i ω ∂P
        rw [integral_cyclicShift_bridge_eq_zero hW hcont v i,
          LISPowerLaw.Proofs.BridgeLaw.integral_bridgePath_eq_zero hW hcont i]
      · intro j
        exact ((hY.hasGaussianLaw_eval j).memLp_two).integrable (by norm_num)
    · intro j
      exact ((hX.hasGaussianLaw_eval j).memLp_two).integrable (by norm_num)
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    change covarianceBilin (P.map (fun ω => WithLp.toLp 2 (J.restrict (X · ω)))) x x =
      covarianceBilin (P.map (fun ω => WithLp.toLp 2 (J.restrict (Y · ω)))) x x
    simp only [Finset.restrict_def]
    rw [covarianceBilin_apply_pi (ι := ↑J)
        (fun i : ↑J => (hX.hasGaussianLaw_eval i).memLp_two),
      covarianceBilin_apply_pi (ι := ↑J)
        (fun i : ↑J => (hY.hasGaussianLaw_eval i).memLp_two)]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [covariance_cyclicShift_bridge hW hcont v i j,
      LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont i j]
/-- A measurable continuous-path version of the packet's fixed cyclic shift. -/
theorem exists_measurable_cyclicShift_bridgePath_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (v : I) :
    ∃ X : Ω → C(I, ℝ), Measurable X ∧ ∀ᵐ ω ∂P, ∀ t : I,
      X ω t = cyclicShift (bridgePath W hcont ω) v t := by
  obtain ⟨X, hX, hXeq⟩ :=
    LISPowerLaw.Proofs.BridgeLaw.exists_measurable_cyclicShift_bridgePath_version
      hW hcont v
  refine ⟨X, hX, ?_⟩
  filter_upwards [hXeq,
    LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
    with ω hω hend t
  rw [hω t]
  exact (cyclicShift_eq_cyclicPoint_eval hend v t).symm

/-- For every fixed shift, a continuous-path version of the shifted bridge has the original
Brownian bridge path law. -/
theorem map_cyclicShift_bridge_fixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (v : I) :
    ∃ X : Ω → C(I, ℝ), Measurable X ∧
      (∀ᵐ ω ∂P, ∀ t : I, X ω t = cyclicShift (bridgePath W hcont ω) v t) ∧
      P.map X = P.map (fun ω => bridgePath W hcont ω) := by
  obtain ⟨X, hXmeas, hXeq⟩ :=
    exists_measurable_cyclicShift_bridgePath_version hW hcont v
  have hYmeas : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hpathLaw := LISPowerLaw.Proofs.LawTransfer.continuousPath_map_eq_of_finDim_map_eq
    X (fun ω => bridgePath W hcont ω) hXmeas.aemeasurable hYmeas (by
      intro J
      have hXfd : (fun ω => J.restrict (fun t => X ω t)) =ᵐ[P]
          (fun ω => J.restrict (fun t => cyclicShift (bridgePath W hcont ω) v t)) := by
        filter_upwards [hXeq] with ω hω
        funext t
        exact hω t
      calc
        P.map (fun ω => J.restrict (fun t => X ω t)) =
            P.map (fun ω => J.restrict
              (fun t => cyclicShift (bridgePath W hcont ω) v t)) := Measure.map_congr hXfd
        _ = P.map (fun ω => J.restrict (fun t => bridgePath W hcont ω t)) :=
          finiteDim_map_cyclicShift_bridge_eq hW hcont v J
        _ = P.map (fun ω => J.restrict (fun t => bridgePath W hcont ω t)) := rfl)
  exact ⟨X, hXmeas, hXeq, hpathLaw⟩

end LISPowerLaw.Proofs.BridgeDecomp

end
