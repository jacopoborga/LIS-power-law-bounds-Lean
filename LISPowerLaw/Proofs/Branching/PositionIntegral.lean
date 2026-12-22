module

public import LISPowerLaw.Proofs.Branching.SampleLaw
public import LISPowerLaw.Proofs.Branching.CellUniformRescale

/-! Uniformity of a single position against any weight constant throughout its cell. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

def uniformReal := (volume : Measure ℝ).restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure uniformReal := ⟨by simp [uniformReal]⟩

theorem pos_integral_cell {f : C(I, ℝ)} {t : I} {h : ℝ} (ht : live f t h)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v in cellOf f t h, φ (pos f v h) =
      (∫⁻ w, φ w ∂uniformReal) * volume (cellOf f t h) := by
  let a := (ends f t h).1
  let b := (ends f t h).2
  let R := fun x : ℝ => (x - a) / ((b : ℝ) - a)
  have hR : Measurable R := by unfold R; fun_prop
  have hm : ((volume : Measure I).restrict (cellOf f t h)).map Subtype.val =
      (volume : Measure ℝ).restrict (Set.Icc (a : ℝ) (b : ℝ)) := by
    rw [ht.interval,restrict_Ioo_eq_restrict_Icc]
    change ((volume : Measure I).restrict (Subtype.val ⁻¹' Set.Icc (a : ℝ) (b : ℝ))).map
      Subtype.val = _
    rw [← Measure.restrict_map measurable_subtypeVal measurableSet_Icc,
      unitInterval.measurePreserving_subtypeVal.map_eq,Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc a.property.1 b.property.2)]
  have he : Set.EqOn (fun v => φ (pos f v h)) (fun v : I => φ (R v)) (cellOf f t h) := by
    intro v hv
    obtain ⟨hl,hr⟩ := cellEndpoints_eq_of_mem_cell hv
    simp only [pos,← hl,← hr]
    rfl
  rw [setLIntegral_congr_fun (isOpen_cellOf _ _ _).measurableSet he,
    ← lintegral_map (show Measurable fun x => φ (R x) from hφ.comp hR) measurable_subtypeVal,
    hm,← lintegral_map hφ hR]
  have hab : (a : ℝ) < b := ht.width
  rw [show R = fun x : ℝ => (x - a) / ((b : ℝ) - a) from rfl,
    map_volume_restrict_Icc_affine_rescale hab,lintegral_smul_measure,ht.interval,
    unitInterval.volume_Ioo,mul_comm]
  rfl

theorem pos_integral_path (f : C(I, ℝ)) (h : ℝ) (W : I → ℝ≥0∞)
    (hz : ∀ t, ¬live f t h → W t = 0)
    (hinv : ∀ t v, live f t h → v ∈ cellOf f t h → W t = W v)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ t, φ (pos f t h) * W t = (∫⁻ w, φ w ∂uniformReal) * ∫⁻ t, W t := by
  let D := {C : Set I | ∃ t, live f t h ∧ C = cellOf f t h}
  let A := fun c : D => c.val
  have ho (c : D) : IsOpen (A c) := by
    obtain ⟨t,_,he⟩ := c.property
    change IsOpen c.val
    rw [he]; exact isOpen_cellOf f t h
  have hn (c : D) : (A c).Nonempty := by
    obtain ⟨t,ht,he⟩ := c.property
    exact ⟨t,show t ∈ c.val by rw [he]; exact ht.self⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro c d hne
    apply Set.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨t,_,he⟩ := c.property
    obtain ⟨u,_,he'⟩ := d.property
    apply hne
    apply Subtype.ext
    change v ∈ c.val at hv
    change v ∈ d.val at hv'
    rw [he] at hv
    rw [he'] at hv'
    rw [he,he',show cellOf f t h = cellOf f v h from connectedComponentIn_eq hv,
      show cellOf f u h = cellOf f v h from connectedComponentIn_eq hv']
  have : Countable D := hd.countable_of_isOpen_disjoint ho hn
  have hm (c : D) := (ho c).measurableSet
  have hsum (G : I → ℝ≥0∞) (hG : ∀ t, ¬live f t h → G t = 0) :
      (∫⁻ t, G t) = ∑' c : D, ∫⁻ t in A c, G t := by
    rw [← lintegral_iUnion hm hd,← lintegral_indicator (MeasurableSet.iUnion hm)]
    apply lintegral_congr
    intro t
    by_cases ht : live f t h
    · exact (Set.indicator_of_mem (Set.mem_iUnion.mpr
        ⟨⟨cellOf f t h,t,ht,rfl⟩,ht.self⟩) G).symm
    · simp [Set.indicator,hG t ht]
  rw [hsum _ (fun t ht => by rw [hz t ht,mul_zero]),hsum W hz,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro c
  obtain ⟨t,ht,he⟩ := c.property
  have he' : A c = cellOf f t h := he
  rw [he']
  have hw : Set.EqOn W (fun _ => W t) (cellOf f t h) :=
    fun v hv => (hinv t v ht hv).symm
  have hm' := (isOpen_cellOf f t h).measurableSet
  have hp : Measurable (fun v => φ (pos f v h)) :=
    hφ.comp (meas_pos measurable_const measurable_id h)
  rw [setLIntegral_congr_fun hm' (show Set.EqOn (fun v => φ (pos f v h) * W v)
    (fun v => φ (pos f v h) * W t) (cellOf f t h) from fun v hv => congrArg (φ (pos f v h) * ·) (hw hv)),
    lintegral_mul_const _ hp,pos_integral_cell ht φ hφ,setLIntegral_congr_fun hm' hw,
    setLIntegral_const]
  ac_rfl

variable {k : ℕ}

def Xpos (h : ℝ) (i : Fin k) (x : Sample k) := pos x.1.1 (x.1.2 i) h

theorem meas_Xpos (h : ℝ) (i : Fin k) : Measurable (Xpos h i) :=
  meas_pos measurable_fst.fst ((measurable_pi_apply i).comp measurable_fst.snd) h

theorem pos_integral (Q : Measure C(I, ℝ)) [IsProbabilityMeasure Q] (p : I) (h : ℝ)
    (i : Fin k) (W : Sample k → ℝ≥0∞) (hW : Measurable W)
    (hz : ∀ x, ¬live x.1.1 (x.1.2 i) h → W x = 0)
    (hinv : ∀ (f : C(I, ℝ)) (u : Fin k → I) s t v, live f t h → v ∈ cellOf f t h →
      W ((f, Function.update u i t),s) = W ((f, Function.update u i v),s))
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (Xpos h i x) * W x ∂sampleLaw Q p k =
      (∫⁻ w, φ w ∂uniformReal) * ∫⁻ x, W x ∂sampleLaw Q p k := by
  let c := ∫⁻ w, φ w ∂uniformReal
  have h1 : Measurable fun x => φ (Xpos h i x) * W x := (hφ.comp (meas_Xpos h i)).mul hW
  have h2 : Measurable fun x => c * W x := measurable_const.mul hW
  rw [← lintegral_const_mul _ hW,sampleLaw,lintegral_prod_symm' _ h1,lintegral_prod_symm' _ h2]
  apply lintegral_congr
  intro s
  have h1s : Measurable fun z => φ (Xpos h i (z,s)) * W (z,s) := h1.comp measurable_prodMk_right
  have h2s : Measurable fun z => c * W (z,s) := h2.comp measurable_prodMk_right
  rw [lintegral_prod _ h1s.aemeasurable, lintegral_prod _ h2s.aemeasurable]
  apply lintegral_congr
  intro f
  unfold tagsLaw
  apply lintegral_eq_of_lmarginal_eq {i}
    (h1.comp (measurable_prodMk_left.prodMk measurable_const))
    (h2.comp (measurable_prodMk_left.prodMk measurable_const))
  funext u
  rw [lmarginal_singleton,lmarginal_singleton]
  have hw : Measurable fun t => W ((f, Function.update u i t),s) :=
    hW.comp ((measurable_const.prodMk (measurable_update u)).prodMk measurable_const)
  simp only [Function.comp_apply, Xpos, Function.update_self]
  rw [lintegral_const_mul _ hw]
  exact pos_integral_path f h _ (fun t ht => hz _ (by simpa using ht)) (hinv f u s) φ hφ

end

end LISPowerLaw.Proofs.Branching

end
