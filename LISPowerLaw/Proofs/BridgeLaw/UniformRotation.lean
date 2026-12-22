module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import LISPowerLaw.Proofs.BridgeLaw.BridgeCyclicKernel

/-! Uniform time is invariant under a path-dependent cyclic rotation. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

def unitCircleMap (u : I) : UnitAddCircle := (u : ℝ)

private theorem measurePreserving_unitCircleMap :
    MeasurePreserving unitCircleMap (volume : Measure I) (volume : Measure UnitAddCircle) := by
  have hsub : MeasurePreserving (fun u : I => (u : ℝ)) (volume : Measure I)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    MeasureTheory.measurePreserving_subtypeVal measurableSet_Icc
  have hres : (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hmk := UnitAddCircle.measurePreserving_mk (0 : ℝ)
  have hmk' : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      (volume : Measure UnitAddCircle) := by
    refine ⟨hmk.measurable, ?_⟩
    rw [hres]
    simpa only [zero_add, UnitAddCircle] using hmk.map_eq
  change MeasurePreserving (fun u : I => ((u : ℝ) : UnitAddCircle))
    (volume : Measure I) (volume : Measure UnitAddCircle)
  exact hmk'.comp hsub

noncomputable def rotateI (τ u : I) : I :=
  Set.projIcc 0 1 zero_le_one (Int.fract ((τ : ℝ) + (u : ℝ)))

private theorem unitCircleMap_rotateI (τ u : I) :
    unitCircleMap (rotateI τ u) = (τ : UnitAddCircle) + unitCircleMap u := by
  have hproj : rotateI τ u =
      ⟨Int.fract ((τ : ℝ) + (u : ℝ)),
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ :=
    Set.projIcc_of_mem _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  change ((rotateI τ u : ℝ) : UnitAddCircle) = _
  rw [hproj]
  simp only [unitCircleMap, AddCircle.coe_fract, AddCircle.coe_add]

noncomputable def circleRepresentative (z : UnitAddCircle) : I :=
  ⟨((AddCircle.equivIoc 1 0 z : Ioc (0 : ℝ) (0 + 1)) : ℝ),
    le_of_lt (AddCircle.equivIoc 1 0 z).property.1,
    by simpa only [zero_add] using (AddCircle.equivIoc 1 0 z).property.2⟩

noncomputable def circlePathEval (f : C(I, ℝ)) (z : UnitAddCircle) : ℝ :=
  f (circleRepresentative z)

private theorem circlePathEval_unitCircleMap (f : C(I, ℝ)) (hend : f 0 = f 1) (u : I) :
    circlePathEval f (unitCircleMap u) = f u := by
  by_cases hu : (u : ℝ) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    subst u
    have hrep : AddCircle.equivIoc 1 0 (0 : UnitAddCircle) =
        ⟨(1 : ℝ), by constructor <;> norm_num⟩ := by
      have hcoe : ((1 : ℝ) : UnitAddCircle) = 0 := by norm_num
      rw [← hcoe]
      exact AddCircle.equivIoc_coe_eq (by norm_num : (1 : ℝ) ∈ Ioc (0 : ℝ) (0 + 1))
    have hrepVal : circleRepresentative (0 : UnitAddCircle) = (1 : I) := by
      apply Subtype.ext
      change ((AddCircle.equivIoc 1 0 (0 : UnitAddCircle) : Ioc (0 : ℝ) (0 + 1)) : ℝ) = 1
      exact congrArg Subtype.val hrep
    change f (circleRepresentative (unitCircleMap (0 : I))) = f (0 : I)
    rw [show unitCircleMap (0 : I) = 0 by norm_num [unitCircleMap], hrepVal, hend]
  · have huIoc : (u : ℝ) ∈ Ioc (0 : ℝ) (0 + 1) := by
      simpa only [zero_add] using
        (show (u : ℝ) ∈ Ioc (0 : ℝ) 1 from
          ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu), u.2.2⟩)
    have hrep := AddCircle.equivIoc_coe_eq huIoc
    have heq : circleRepresentative (unitCircleMap u) = u := by
      apply Subtype.ext
      change ((AddCircle.equivIoc 1 0 (unitCircleMap u) : Ioc (0 : ℝ) (0 + 1)) : ℝ) = (u : ℝ)
      exact congrArg Subtype.val hrep
    change f (circleRepresentative (unitCircleMap u)) = f u
    rw [heq]

/-- For a continuous loop, cyclically rotating its argument preserves its uniform-time law. -/
theorem map_rotateI_path_volume_eq (f : C(I, ℝ)) (hend : f 0 = f 1) (τ : I) :
    Measure.map (fun u : I => f (rotateI τ u)) (volume : Measure I) =
      Measure.map (fun u : I => f u) (volume : Measure I) := by
  have hrepMeas : Measurable circleRepresentative := by
    have hreal : Measurable (fun z : UnitAddCircle =>
        ((AddCircle.equivIoc 1 0 z : Ioc (0 : ℝ) (0 + 1)) : ℝ)) :=
      measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable
    exact Measurable.subtype_mk (p := fun x : ℝ => x ∈ I) hreal
      (h := fun z => ⟨le_of_lt (AddCircle.equivIoc 1 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIoc 1 0 z).property.2⟩)
  have hEval : Measurable (circlePathEval f) := by
    exact continuous_eval.measurable.comp (measurable_const.prodMk hrepMeas)
  have hrot : MeasurePreserving (fun u : I => unitCircleMap (rotateI τ u))
      (volume : Measure I) (volume : Measure UnitAddCircle) := by
    have hadd : MeasurePreserving (fun z : UnitAddCircle => (τ : UnitAddCircle) + z)
        (volume : Measure UnitAddCircle) (volume : Measure UnitAddCircle) :=
      measurePreserving_add_left volume (τ : UnitAddCircle)
    have h := hadd.comp measurePreserving_unitCircleMap
    have heq : (fun u : I => unitCircleMap (rotateI τ u)) =
        fun u => (τ : UnitAddCircle) + unitCircleMap u := by
      funext u
      exact unitCircleMap_rotateI τ u
    simpa [Function.comp_def, heq] using h
  have hbase : MeasurePreserving unitCircleMap (volume : Measure I)
      (volume : Measure UnitAddCircle) := measurePreserving_unitCircleMap
  have hrotLaw : (volume : Measure I).map
      (fun u : I => circlePathEval f (unitCircleMap (rotateI τ u))) =
      (volume : Measure UnitAddCircle).map (circlePathEval f) := by
    calc
      _ = (volume : Measure I).map (circlePathEval f ∘ fun u => unitCircleMap (rotateI τ u)) := rfl
      _ = ((volume : Measure I).map (fun u => unitCircleMap (rotateI τ u))).map (circlePathEval f) :=
        (Measure.map_map hEval hrot.measurable).symm
      _ = (volume : Measure UnitAddCircle).map (circlePathEval f) := by rw [hrot.map_eq]
  have hbaseLaw : (volume : Measure I).map
      (fun u : I => circlePathEval f (unitCircleMap u)) =
      (volume : Measure UnitAddCircle).map (circlePathEval f) := by
    calc
      _ = (volume : Measure I).map (circlePathEval f ∘ unitCircleMap) := rfl
      _ = ((volume : Measure I).map unitCircleMap).map (circlePathEval f) :=
        (Measure.map_map hEval hbase.measurable).symm
      _ = (volume : Measure UnitAddCircle).map (circlePathEval f) := by rw [hbase.map_eq]
  have hrotEval : (fun u : I => f (rotateI τ u)) =ᵐ[volume]
      fun u => circlePathEval f (unitCircleMap (rotateI τ u)) := by
    filter_upwards [] with u
    exact (circlePathEval_unitCircleMap f hend (rotateI τ u)).symm
  have hbaseEval : (fun u : I => f u) =ᵐ[volume]
      fun u => circlePathEval f (unitCircleMap u) := by
    filter_upwards [] with u
    exact (circlePathEval_unitCircleMap f hend u).symm
  calc
    Measure.map (fun u : I => f (rotateI τ u)) (volume : Measure I) =
        (volume : Measure I).map
          (fun u => circlePathEval f (unitCircleMap (rotateI τ u))) :=
      Measure.map_congr hrotEval
    _ = (volume : Measure UnitAddCircle).map (circlePathEval f) := hrotLaw
    _ = (volume : Measure I).map (fun u => circlePathEval f (unitCircleMap u)) := hbaseLaw.symm
    _ = Measure.map (fun u : I => f u) (volume : Measure I) :=
      (Measure.map_congr hbaseEval).symm

end LISPowerLaw.Proofs.BridgeLaw

end
