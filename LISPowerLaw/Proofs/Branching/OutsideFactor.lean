module

public import LISPowerLaw.Proofs.Branching.OutsideInvariant

/-! Borel factorization through the outside observations using countably many evaluations. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

open TopologicalSpace

abbrev Outside := ℝ × ℝ × (I → ℝ)

def code (z : Outside) := (z.1,z.2.1,z.2.2 0,z.2.2 1,fun n => z.2.2 (denseSeq I n))

theorem meas_code : Measurable code := by unfold code; fun_prop

theorem sameOutside_of_code {f g : C(I, ℝ)} {t v : I} {h : ℝ}
    (ht : live f t h) (hv : live g v h)
    (he : code (outside f t h) = code (outside g v h)) : SameOutside f g t v h := by
  have hlo : cellLo f t h = cellLo g v h := congrArg Prod.fst he
  have hhi : cellHi f t h = cellHi g v h := congrArg (fun z => z.2.1) he
  have hc : cellOf f t h = cellOf g v h := by
    ext x
    rw [mem_cellOf_iff_between_endpoints ht.1 ht.2,
      mem_cellOf_iff_between_endpoints hv.1 hv.2,hlo,hhi]
  refine ⟨ht,hv,hc,?_⟩
  have heq (x : I) (hx : x ∉ cellOf f t h)
      (he' : (outside f t h).2.2 x = (outside g v h).2.2 x) : f x = g x := by
    have hx' : x ∉ cellOf g v h := by rwa [← hc]
    simpa only [outside,ite_eq_right hx,ite_eq_right hx'] using he'
  have hopen (S : Set I) (ho : IsOpen S) (hs : S ⊆ (cellOf f t h)ᶜ) :
      Set.EqOn f g (closure S) := by
    have hsub : S ∩ Set.range (denseSeq I) ⊆ {x | f x = g x} := by
      rintro _ ⟨hx,n,rfl⟩
      exact heq _ (hs hx) (congrArg (fun z => z.2.2.2.2 n) he)
    have hd : Dense (Set.range (denseSeq I)) := denseRange_denseSeq I
    exact closure_minimal ((hd.open_subset_closure_inter ho).trans
      (closure_minimal hsub (isClosed_eq f.continuous g.continuous)))
      (isClosed_eq f.continuous g.continuous)
  intro x hx
  change x ∉ cellOf f t h at hx
  rw [ht.interval,Set.mem_Ioo,not_and_or] at hx
  rcases hx with hx | hx
  · by_cases ha : 0 < (ends f t h).1
    · have h' := hopen (Set.Iio (ends f t h).1) isOpen_Iio (by
        rw [ht.interval]; exact fun y hy hy' => (not_lt_of_ge hy.le) hy'.1)
      rw [closure_Iio' (a := (ends f t h).1) ⟨0,ha⟩] at h'
      exact h' (le_of_not_gt hx)
    · have hx0 : x = 0 := le_antisymm ((le_of_not_gt hx).trans (le_of_not_gt ha)) bot_le
      subst x
      exact heq _ (by rw [ht.interval]; exact fun hm => hx hm.1) (congrArg (fun z => z.2.2.1) he)
  · by_cases hb : (ends f t h).2 < 1
    · have h' := hopen (Set.Ioi (ends f t h).2) isOpen_Ioi (by
        rw [ht.interval]; exact fun y hy hy' => (not_lt_of_ge hy.le) hy'.2)
      rw [closure_Ioi' (a := (ends f t h).2) ⟨1,hb⟩] at h'
      exact h' (le_of_not_gt hx)
    · have hx1 : x = 1 := le_antisymm le_top ((le_of_not_gt hb).trans (le_of_not_gt hx))
      subst x
      exact heq _ (by rw [ht.interval]; exact fun hm => hx hm.2) (congrArg (fun z => z.2.2.2.1) he)

theorem factor_borel {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {F : X → Y} (hF : Measurable F)
    {W : X → ℝ≥0∞} (hW : Measurable W)
    (hinv : ∀ x y, F x = F y → W x = W y) :
    ∃ ψ : Y → ℝ≥0∞, Measurable ψ ∧ W = ψ ∘ F := by
  have hm : Measurable[MeasurableSpace.comap F inferInstance] W := by
    intro S hS
    have hd : Disjoint (F '' (W ⁻¹' S)) (F '' (W ⁻¹' S)ᶜ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact hy (show W y ∈ S by rw [hinv y x he]; exact hx)
    obtain ⟨T,hT,hdT,hmT⟩ := ((hW hS).analyticSet_image hF).measurablySeparable
      ((hW hS).compl.analyticSet_image hF) hd
    refine ⟨T,hmT,Set.ext fun x => ⟨fun hx => by_contra fun hn =>
      Set.disjoint_left.mp hdT ⟨x,hn,rfl⟩ hx,fun hx => hT ⟨x,hx,rfl⟩⟩⟩
  exact hm.exists_eq_measurable_comp

theorem factor_outside (h : ℝ) (W : C(I, ℝ) × I → ℝ≥0∞) (hW : Measurable W)
    (hinv : ∀ f g t v, SameOutside f g t v h → W (f,t) = W (g,v)) :
    ∃ ψ : Outside → ℝ≥0∞, Measurable ψ ∧
      ∀ f t, live f t h → W (f,t) = ψ (outside f t h) := by
  let S := {x : C(I, ℝ) × I | live x.1 x.2 h}
  have hS : MeasurableSet S := meas_live measurable_fst measurable_snd h
  let : StandardBorelSpace S := hS.standardBorel
  let F := fun x : S => code (outside x.val.1 x.val.2 h)
  have hF : Measurable F := by
    have heq : F = fun x : S => code (rationalOutsideProxy (x.val.1,x.val.2,h)) := by
      funext x
      rw [rationalOutsideProxy_eq_outside_of_active _ _ _ x.property.1 x.property.2]
    rw [heq]
    exact meas_code.comp (measurable_rationalOutsideProxy.comp (by fun_prop))
  obtain ⟨ψ,hψ,he⟩ := factor_borel hF (hW.comp measurable_subtypeVal)
    (fun x y he => hinv _ _ _ _ (sameOutside_of_code x.property y.property he))
  exact ⟨ψ ∘ code,hψ.comp meas_code,fun f t ht => congrFun he ⟨(f,t),ht⟩⟩

theorem raw_factor {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {F : C(I, ℝ) → Y} (hF : Measurable F) :
    ∃ G : (I → ℝ) → Y, Measurable G ∧ ∀ f : C(I, ℝ), F f = G f := by
  have hgen : (inferInstance : MeasurableSpace C(I, ℝ)) =
      MeasurableSpace.comap (fun f : C(I, ℝ) => (f : I → ℝ)) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp [MeasurableSpace.pi, MeasurableSpace.comap_iSup, Function.comp_def]
  have hm : Measurable[MeasurableSpace.comap (fun f : C(I, ℝ) => (f : I → ℝ))
      inferInstance] F := hgen ▸ hF
  obtain ⟨G,hG,he⟩ := hm.exists_eq_measurable_comp
  exact ⟨G,hG,congrFun he⟩

end

end LISPowerLaw.Proofs.Branching

end
