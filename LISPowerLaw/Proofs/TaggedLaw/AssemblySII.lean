module
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyLaw
public import LISPowerLaw.Proofs.Subordinator.Markov

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The killed Markov decomposition becomes a real-valued Markov decomposition once the path
is almost surely finite. -/
theorem taggedKilledProcess_realMarkovDecomposition
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) (u : ℝ≥0) :
    ∃ X' : ℝ≥0 → Ω → ℝ,
      (∀ v, Measurable (X' v)) ∧
      P.map (fun ω v => X' v ω) =
        P.map (fun ω v => (taggedLampertiXi (e ω)
          (hU.aemeasurable.mk U ω) v).toENNReal.toReal) ∧
      IndepFun (fun ω v => X' v ω)
        (fun ω (r : Set.Iic u) =>
          (taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) r).toENNReal.toReal) P ∧
      ∀ᵐ ω ∂P, ∀ v, (taggedLampertiXi (e ω)
        (hU.aemeasurable.mk U ω) (u + v)).toENNReal.toReal =
          (taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) u).toENNReal.toReal + X' v ω := by
  let U₀ := hU.aemeasurable.mk U
  obtain ⟨X, hXm, _hX0, ⟨hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  have hfinite : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ≠ ⊤ := by
    filter_upwards [ae_taggedLampertiXi_finite_all P e U he_meas he hU hU_ind,
      hU.aemeasurable.ae_eq_mk] with ω hω hu
    intro t
    rw [hX]
    exact EReal.toENNReal_ne_top_iff.mpr (by simpa [U₀, hu] using hω t)
  obtain ⟨X', hX'm, hfactor, hinc⟩ := hmarkov u
  let Parent : Ω → ℝ≥0 → ℝ≥0∞ := fun ω t => X t ω
  let Future : Ω → ℝ≥0 → ℝ≥0∞ := fun ω t => X' t ω
  let Past : Ω → Set.Iic u → ℝ≥0∞ := fun ω t => X t.1 ω
  have hParentMeas : Measurable Parent := measurable_pi_iff.2 hXm
  have hFutureMeas : Measurable Future := measurable_pi_iff.2 hX'm
  have hPastMeas : Measurable Past := by
    apply measurable_pi_iff.2
    intro t
    exact hXm t.1
  let Alive : Set Ω := {ω | X u ω ≠ ⊤}
  have hAlive : ∀ᵐ ω ∂P, ω ∈ Alive := by
    filter_upwards [hfinite] with ω hω
    exact hω u
  have hAliveMeas : MeasurableSet[MeasurableSpace.comap Past inferInstance] Alive := by
    change ∃ S : Set (Set.Iic u → ℝ≥0∞), MeasurableSet S ∧ Past ⁻¹' S = Alive
    refine ⟨{f | f ⟨u, le_rfl⟩ ≠ ⊤},
      measurable_pi_apply (⟨u, le_rfl⟩ : Set.Iic u)
        (measurableSet_singleton ⊤).compl, ?_⟩
    ext ω
    rfl
  have hpathLaw : P.map Future = P.map Parent := by
    apply Measure.ext
    intro B hB
    have hfac := hfactor Alive hAliveMeas (by intro ω hω; exact hω) B hB
    have hleft : P (Alive ∩ Future ⁻¹' B) = P (Future ⁻¹' B) :=
      Measure.measure_inter_eq_of_ae hAlive
    have hAliveMeasure : P Alive = 1 := by
      calc
        P Alive = P (Alive ∩ Set.univ) := by simp
        _ = P Set.univ := Measure.measure_inter_eq_of_ae hAlive
        _ = 1 := measure_univ
    rw [hleft, hAliveMeasure, one_mul] at hfac
    rw [Measure.map_apply_of_aemeasurable hFutureMeas.aemeasurable hB,
      Measure.map_apply_of_aemeasurable hParentMeas.aemeasurable hB]
    exact hfac
  have hind : IndepFun Future Past P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S C hS hC
    let A : Set Ω := Past ⁻¹' C
    let D : Set Ω := A ∩ Alive
    have hD : MeasurableSet[MeasurableSpace.comap Past inferInstance] D := by
      change ∃ T : Set (Set.Iic u → ℝ≥0∞), MeasurableSet T ∧ Past ⁻¹' T = D
      refine ⟨C ∩ {f | f ⟨u, le_rfl⟩ ≠ ⊤},
        MeasurableSet.inter hC (measurable_pi_apply (⟨u, le_rfl⟩ : Set.Iic u)
          (measurableSet_singleton ⊤).compl), ?_⟩
      ext ω
      rfl
    have hDsub : D ⊆ Alive := by intro ω hω; exact hω.2
    have hfac := hfactor D hD hDsub S hS
    have hL : P (D ∩ Future ⁻¹' S) = P (A ∩ Future ⁻¹' S) := by
      calc
        P (D ∩ Future ⁻¹' S) = P (Alive ∩ (A ∩ Future ⁻¹' S)) := by
          congr 1
          ext ω
          simp [D, A, and_left_comm, and_comm]
        _ = P (A ∩ Future ⁻¹' S) := Measure.measure_inter_eq_of_ae hAlive
    have hR : P D = P A := by
      calc
        P D = P (Alive ∩ A) := by
          congr 1
          ext ω
          simp [D, A, and_comm]
        _ = P A := Measure.measure_inter_eq_of_ae hAlive
    have hfac' : P (A ∩ Future ⁻¹' S) = P A * P (Parent ⁻¹' S) := by
      rw [hL, hR] at hfac
      simpa [Parent] using hfac
    have hmapset : P (Future ⁻¹' S) = P (Parent ⁻¹' S) := by
      rw [← Measure.map_apply_of_aemeasurable hFutureMeas.aemeasurable hS,
        ← Measure.map_apply_of_aemeasurable hParentMeas.aemeasurable hS, hpathLaw]
    calc
      P (Future ⁻¹' S ∩ Past ⁻¹' C) = P (A ∩ Future ⁻¹' S) := by
        congr 1
        ext ω
        simp [A, and_comm]
      _ = P A * P (Parent ⁻¹' S) := hfac'
      _ = P (Future ⁻¹' S) * P (Past ⁻¹' C) := by rw [hmapset]; simp [A, mul_comm]
  let toRealPath : (ℝ≥0 → ℝ≥0∞) → (ℝ≥0 → ℝ) := fun f t => f t |>.toReal
  let toRealPast : (Set.Iic u → ℝ≥0∞) → (Set.Iic u → ℝ) :=
    fun f t => f t |>.toReal
  have htoRealPath : Measurable toRealPath := by
    apply measurable_pi_iff.2
    intro t
    exact ENNReal.measurable_toReal.comp (measurable_pi_apply t)
  have htoRealPast : Measurable toRealPast := by
    apply measurable_pi_iff.2
    intro t
    exact ENNReal.measurable_toReal.comp (measurable_pi_apply t)
  let FutureReal : ℝ≥0 → Ω → ℝ := fun t ω => (X' t ω).toReal
  let FutureRealPath : Ω → ℝ≥0 → ℝ := fun ω t => FutureReal t ω
  let PastReal : Ω → Set.Iic u → ℝ := fun ω t => (X t.1 ω).toReal
  have hrealLaw : P.map FutureRealPath = P.map (fun ω t => (X t ω).toReal) := by
    calc
      P.map FutureRealPath = (P.map Future).map toRealPath := by
        rw [Measure.map_map htoRealPath hFutureMeas]
        rfl
      _ = (P.map Parent).map toRealPath := congrArg (fun μ => μ.map toRealPath) hpathLaw
      _ = P.map (fun ω t => (X t ω).toReal) := by
        rw [Measure.map_map htoRealPath hParentMeas]
        rfl
  have hindReal : IndepFun FutureRealPath PastReal P := by
    have hcomp := hind.comp htoRealPath htoRealPast
    have hF : toRealPath ∘ Future = FutureRealPath := by funext ω t; rfl
    have hP : toRealPast ∘ Past = PastReal := by funext ω t; rfl
    rw [hF, hP] at hcomp
    exact hcomp
  have hincReal : ∀ᵐ ω ∂P, ∀ v,
      (X (u + v) ω).toReal = (X u ω).toReal + (X' v ω).toReal := by
    filter_upwards [hinc, hfinite] with ω hω hωfinite
    intro v
    have hXu : X u ω ≠ ⊤ := hωfinite u
    have hXuv : X (u + v) ω ≠ ⊤ := hωfinite (u + v)
    have hX'v : X' v ω ≠ ⊤ := by
      intro htop
      apply hXuv
      rw [hω hXu v, htop]
      simp
    rw [hω hXu v, ENNReal.toReal_add hXu hX'v]
  refine ⟨FutureReal, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ENNReal.measurable_toReal.comp (hX'm v)
  · simpa only [hX] using hrealLaw
  · simpa [FutureRealPath, PastReal, hX] using hindReal
  · simpa only [hX] using hincReal

/-- The real tagged Lamperti process has stationary independent increments. -/
theorem taggedKilledProcess_hasStatIndepIncrements
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    HasStatIndepIncrementsM (fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal) P := by
  let U₀ := hU.aemeasurable.mk U
  let R : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedLampertiXi (e ω) (U₀ ω) t).toENNReal.toReal
  have hRmeas : ∀ t, Measurable (R t) := by
    intro t
    exact ENNReal.measurable_toReal.comp
      ((measurable_taggedLampertiXi_toENNReal e U₀ he_meas
        hU.aemeasurable.measurable_mk) t)
  have hmarkovReal : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ,
      (∀ v, Measurable (X' v)) ∧
      P.map (fun ω v => X' v ω) = P.map (fun ω v => R v ω) ∧
      IndepFun (fun ω v => X' v ω) (fun ω (r : Set.Iic u) => R r ω) P ∧
      ∀ᵐ ω ∂P, ∀ v, R (u + v) ω = R u ω + X' v ω := by
    intro u
    obtain ⟨X', hX'm, hlaw, hind, hinc⟩ :=
      taggedKilledProcess_realMarkovDecomposition P e U he_meas he hU hU_ind u
    have hparent : (fun ω v => R v ω) = fun ω v =>
        (taggedLampertiXi (e ω) (U₀ ω) v).toENNReal.toReal := by
      funext ω v
      rfl
    simpa only [R, hparent] using ⟨X', hX'm, hlaw, hind, hinc⟩
  have hstatR := Subordinator.hasStatIndepIncrementsM_of_markov R hRmeas hmarkovReal
  have hproc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      R t ω = (taggedLampertiXi (e ω) (U ω) t).toReal := by
    have hfinite := ae_taggedLampertiXi_finite_all P e U he_meas he hU hU_ind
    have hpath := ae_isLampertiPath_taggedFragmentLength P e U₀ he_meas he
      (hU.congr hU.aemeasurable.ae_eq_mk.symm)
    filter_upwards [hfinite, hpath, hU.aemeasurable.ae_eq_mk] with ω hfiniteω hF hu
    intro t
    have hxi : taggedLampertiXi (e ω) (U₀ ω) =
        Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U₀ ω) r) := rfl
    have hnonneg : 0 ≤ (taggedLampertiXi (e ω) (U₀ ω) t).toReal := by
      rw [hxi]
      exact EReal.toReal_nonneg (Lamperti.xiOf_nonneg hF t)
    dsimp [R]
    rw [EReal.toENNReal_of_ne_top (by simpa [hu] using hfiniteω t)]
    rw [ENNReal.toReal_ofReal hnonneg]
    rw [hu]
  constructor
  · intro s t
    have hmap : P.map (fun ω => (taggedLampertiXi (e ω) (U ω) t).toReal) =
        P.map (R t) := Measure.map_congr (hproc.mono fun ω hω => (hω t).symm)
    have hinc : (fun ω => (taggedLampertiXi (e ω) (U ω) (s + t)).toReal -
        (taggedLampertiXi (e ω) (U ω) s).toReal) =ᵐ[P]
        fun ω => R (s + t) ω - R s ω := by
      filter_upwards [hproc] with ω hω
      rw [hω (s + t), hω s]
    have hlaw := (hasLaw_congr hinc).mpr (hstatR.1 s t)
    rw [← hmap] at hlaw
    exact hlaw
  · intro n s t hst hdisj
    have hinc : ∀ i, (fun ω => (taggedLampertiXi (e ω) (U ω) (t i)).toReal -
        (taggedLampertiXi (e ω) (U ω) (s i)).toReal) =ᵐ[P]
        fun ω => R (t i) ω - R (s i) ω := by
      intro i
      filter_upwards [hproc] with ω hω
      rw [hω (t i), hω (s i)]
    exact iIndepFun.congr (fun i => (hinc i).symm)
      (hstatR.2 n s t hst hdisj)

end LISPowerLaw.Proofs.TaggedLaw

end
