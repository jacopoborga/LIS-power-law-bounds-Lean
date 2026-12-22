module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Proofs.Setup.JointMinBetween

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Setup

open LISPowerLaw

theorem infinitePi_map_finRestrict {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (v : ℕ → α) (i : Fin n) => v i) =
      Measure.pi (fun _ : Fin n => μ) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hrm : Measurable (fun (v : ℕ → α) (i : Fin n) => v i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply hrm (MeasurableSet.univ_pi hs)]
  classical
  let t : ℕ → Set α := fun j => if h : j < n then s ⟨j, h⟩ else Set.univ
  have ht : ∀ j, MeasurableSet (t j) := fun j => by
    by_cases h : j < n
    · simp only [t, h, ↓reduceDIte]; exact hs _
    · simp only [t, h, ↓reduceDIte]; exact MeasurableSet.univ
  have hset : (fun (v : ℕ → α) (i : Fin n) => v i) ⁻¹' (Set.univ.pi s) =
      ((Finset.univ.image (fun i : Fin n => (i : ℕ)) : Finset ℕ) : Set ℕ).pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, t]
    constructor
    · intro h i
      simpa using h i
    · intro h i
      simpa using h i
  rw [hset, Measure.infinitePi_pi _ (fun j _ => ht j), Finset.prod_image (fun a _ b _ h => Fin.ext h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [t]

theorem condIID_core {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Y} (hX : Measurable X)
    {U : ℕ → Ω → I} (hU : ∀ i, Measurable (U i))
    (hlaw : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hind : IndepFun X (fun ω i => U i ω) P) {G : Y → I → I × I}
    (hG : Measurable (Function.uncurry G)) {Mhat : Y → ProbabilityMeasure (I × I)}
    (hMhat : Measurable[_, borel (ProbabilityMeasure (I × I))] Mhat)
    (hMG : ∀ y, (Mhat y : Measure (I × I)) = (volume : Measure I).map (G y)) :
    IsCondIIDSample P (fun ω => Mhat (X ω)) (fun i ω => G (X ω) (U i ω)) := by
  intro n A hA B hB
  set Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I) with hPi
  set V : Ω → (ℕ → I) := fun ω i => U i ω with hV
  have hVm : Measurable V := measurable_pi_iff.2 hU
  have hjoint : P.map (fun ω => (X ω, V ω)) = (P.map X).prod Pi := by
    rw [← hlaw.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hVm.aemeasurable).1 hind
  set SA : Set (Y × (ℕ → I)) := {q | (fun i : Fin n => G q.1 (q.2 i)) ∈ A} with hSA
  have hSAm : MeasurableSet SA := by
    have : Measurable fun q : Y × (ℕ → I) => (fun i : Fin n => G q.1 (q.2 i)) :=
      measurable_pi_iff.2 fun i =>
        hG.comp (measurable_fst.prodMk ((measurable_pi_apply (i : ℕ)).comp measurable_snd))
    exact this hA
  have hMB : MeasurableSet (Mhat ⁻¹' B) := hMhat hB
  -- the key identity for fixed `y`
  have hkey : ∀ y, Pi (Prod.mk y ⁻¹' SA) = Measure.pi (fun _ : Fin n => (Mhat y : Measure (I × I))) A := by
    intro y
    have hr : Measurable fun (v : ℕ → I) (i : Fin n) => v i :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have hgy : Measurable fun (w : Fin n → I) (i : Fin n) => G y (w i) :=
      measurable_pi_iff.2 fun i => (hG.comp (measurable_const.prodMk (measurable_pi_apply i)))
    have : Prod.mk y ⁻¹' SA = (fun (v : ℕ → I) (i : Fin n) => v i) ⁻¹'
        ((fun (w : Fin n → I) (i : Fin n) => G y (w i)) ⁻¹' A) := rfl
    rw [this, ← Measure.map_apply hr (hgy hA), hPi, infinitePi_map_finRestrict,
      ← Measure.map_apply hgy hA]
    have hGy : Measurable (G y) := hG.comp measurable_prodMk_left
    rw [Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure I)) (f := fun _ => G y)
      (fun i => hGy.aemeasurable)]
    simp only [hMG y]
  have hgm : Measurable fun y => Measure.pi (fun _ : Fin n => (Mhat y : Measure (I × I))) A := by
    simp_rw [← hkey]
    exact measurable_measure_prodMk_left hSAm
  -- left side
  have hL : P {ω | Mhat (X ω) ∈ B ∧ (fun i : Fin n => G (X ω) (U i ω)) ∈ A} =
      ∫⁻ y in Mhat ⁻¹' B, Measure.pi (fun _ : Fin n => (Mhat y : Measure (I × I))) A ∂(P.map X) := by
    have hS : MeasurableSet ((Mhat ⁻¹' B) ×ˢ (Set.univ : Set (ℕ → I)) ∩ SA) :=
      (hMB.prod MeasurableSet.univ).inter hSAm
    have : {ω | Mhat (X ω) ∈ B ∧ (fun i : Fin n => G (X ω) (U i ω)) ∈ A} =
        (fun ω => (X ω, V ω)) ⁻¹' ((Mhat ⁻¹' B) ×ˢ (Set.univ : Set (ℕ → I)) ∩ SA) := by
      ext ω; simp [hSA, hV]
    rw [this, ← Measure.map_apply (hX.prodMk hVm) hS, hjoint, Measure.prod_apply hS,
      ← lintegral_indicator hMB]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Mhat ⁻¹' B
    · have : Prod.mk y ⁻¹' ((Mhat ⁻¹' B) ×ˢ (Set.univ : Set (ℕ → I)) ∩ SA) = Prod.mk y ⁻¹' SA := by
        ext v; simp [hy]
      rw [this, hkey, Set.indicator_of_mem hy]
    · have : Prod.mk y ⁻¹' ((Mhat ⁻¹' B) ×ˢ (Set.univ : Set (ℕ → I)) ∩ SA) = ∅ := by
        ext v; simp [hy]
      rw [this, Set.indicator_of_notMem hy]; simp
  rw [hL, Measure.restrict_map hX hMB, lintegral_map hgm hX]
  rfl


end LISPowerLaw.Setup

end
