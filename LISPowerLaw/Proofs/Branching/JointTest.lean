module

public import LISPowerLaw.Proofs.Branching.JointLaw

/-! Pull the finite product law back along the label map and the original sample map. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

variable {k : ℕ} {Q : Measure C(I, ℝ)} [IsProbabilityMeasure Q] {h : ℝ}
  {J : Finset (Fin k)} {π : Fin k → Fin k} {B : Set (Past k)}

def label (J : Finset (Fin k)) (π : Fin k → Fin k) (i : J) : J.image π :=
  ⟨π i,Finset.mem_image_of_mem π i.property⟩

theorem restrict_labels (ν : Measure SignedPath) [IsProbabilityMeasure ν] (L : Finset (Fin k)) :
    MeasurePreserving (fun z : Fin k → SignedPath => fun l : L => z l)
      (Measure.pi fun _ : Fin k => ν) (Measure.pi fun _ : L => ν) := by
  have hind : iIndepFun (fun i (z : Fin k → SignedPath) => z i)
      (Measure.pi fun _ => ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hl : HasLaw (fun z : Fin k → SignedPath => fun l : L => z l)
      (Measure.pi fun _ : L => ν) (Measure.pi fun _ => ν) := by
    apply (hind.restrict L).hasLaw_pi
    intro l
    exact (measurePreserving_eval (fun _ : Fin k => ν) l.val).hasLaw
  exact ⟨by fun_prop, hl.map_eq⟩

def records (h : ℝ) (J : Finset (Fin k)) (x : Sample k) (i : J) : SignedPath × ℝ :=
  (Xstate h i x,Xpos h i x)

theorem meas_records : Measurable (records h J) :=
  measurable_pi_iff.mpr fun _ => (meas_Xstate _ _).prodMk (meas_Xpos _ _)

theorem joint_test (hQ : IsBrownianExcursion id Q) (p : I) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (hB : MeasurableSet B)
    (φ : (J → SignedPath × ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in stratum h J π B, φ (records h J x) ∂sampleLaw Q p k =
      sampleLaw Q p k (stratum h J π B) * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin k => signedLaw Q p).prod
          (Measure.pi fun _ : J => uniformReal)) := by
  let F := fun z : (J.image π → SignedPath) × (J → ℝ) =>
    φ (fun i => (z.1 (label J π i),z.2 i))
  have hF : Measurable F := by unfold F; fun_prop
  have hp := (restrict_labels (signedLaw Q p) (J.image π)).prod
    (MeasurePreserving.id (Measure.pi fun _ : J => uniformReal))
  have hR := hp.hasLaw.lintegral_comp hF.aemeasurable
  have hL := lintegral_map (μ := (sampleLaw Q p k).restrict (stratum h J π B)) hF
    ((meas_states (h := h) (J := J) (π := π)).prodMk (meas_positions (h := h)))
  rw [joint_map hQ p hh J π hB,lintegral_smul_measure] at hL
  refine Eq.trans ?_ (hL.symm.trans (congrArg (sampleLaw Q p k (stratum h J π B) * ·) hR.symm))
  apply setLIntegral_congr_fun (meas_stratum _ _ _ hB)
  intro x hx
  apply congrArg φ
  funext i
  refine Prod.ext ?_ rfl
  let j := rep J π (label J π i)
  have hji : π j = π i := rep_label (label J π i)
  have hm := (hx.2.2 i j).mpr hji.symm
  exact state_eq_of_cell (connectedComponentIn_eq hm) x.2

theorem pullback_test {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : I) (hQ : IsBrownianExcursion id Q) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (hB : MeasurableSet B)
    (X : Ω → Sample k) (hX : HasLaw X (sampleLaw Q p k) P) (A : Set Ω)
    (hpre : X ⁻¹' stratum h J π B = A)
    (φ : (J → SignedPath × ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (Y : Ω → J → SignedPath × ℝ) (heq : ∀ ω ∈ A, Y ω = records h J (X ω)) :
    ∫⁻ ω in A, φ (Y ω) ∂P =
      P A * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin k => signedLaw Q p).prod
          (Measure.pi fun _ : J => uniformReal)) := by
  have hS := meas_stratum h J π hB
  have hA : NullMeasurableSet A P := hpre ▸ hX.aemeasurable.nullMeasurableSet_preimage hS
  have hXR : HasLaw X ((sampleLaw Q p k).restrict (stratum h J π B)) (P.restrict A) := by
    refine ⟨hX.aemeasurable.restrict,?_⟩
    rw [← hX.map_eq,Measure.restrict_map_of_aemeasurable hX.aemeasurable hS,hpre]
  have hmass : P A = sampleLaw Q p k (stratum h J π B) := by
    rw [← hpre]
    exact hX.measure_eq hS
  rw [hmass,← joint_test hQ p hh J π hB φ hφ]
  refine Eq.trans ?_ (hXR.lintegral_comp
    (show Measurable fun x => φ (records h J x) from hφ.comp meas_records).aemeasurable)
  exact setLIntegral_congr_fun₀ hA fun ω hω => congrArg φ (heq ω hω)

end

end LISPowerLaw.Proofs.Branching

end
