module

public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.Setup.W3Perm.Conc1

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma21

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

theorem lem2_1_d_total_order (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P) :
    ∀ᵐ ω ∂P, IsStrictTotalOrder {t : I // IsRegularPoint (e ω) t}
      (fun x y => ExcPrec (e ω) (s ω) x y) := by
  let _ := hp0
  let _ := hp1
  let _ := hs
  let _ := hes
  filter_upwards [LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he]
    with ω hprops
  let f : I → ℝ := e ω
  have hwf (x y : {t : I // IsRegularPoint (e ω) t}) (hxy : x.1 ≠ y.1) :
      LISPowerLaw.Setup.W3Perm.Wf f x.1 y.1 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨m, hxm, hmy, hmin, _hstrict⟩ :=
        LISPowerLaw.Proofs.Regularity.uniqueMin_of_isRegularPoint (e ω) hprops hlt x.2 y.2
      refine Or.inl ⟨hlt, ⟨m, hxm, hmy, ?_⟩⟩
      intro u hxu huy hne
      exact hmin u hxu huy hne
    · obtain ⟨m, hym, hmx, hmin, _hstrict⟩ :=
        LISPowerLaw.Proofs.Regularity.uniqueMin_of_isRegularPoint (e ω) hprops hgt y.2 x.2
      refine Or.inr ⟨hgt, ⟨m, hym, hmx, ?_⟩⟩
      intro u hyu hux hne
      exact hmin u hyu hux hne
  refine {
    trichotomous := ?_
    irrefl := ?_
    trans := ?_ }
  · intro x y hxy hyx
    by_contra hne
    have hW := hwf x y (by intro heq; exact hne (Subtype.ext heq))
    exact hxy ((hW.anti (s := s ω)).mpr hyx)
  · intro x hxx
    simp [LISPowerLaw.ExcPrec, LISPowerLaw.MinBetween] at hxx
  · intro x y z hxy hyz
    by_cases hxz : x.1 = z.1
    · have hWxy := hwf x y (by
        intro h
        rw [h] at hxy
        simp [LISPowerLaw.ExcPrec, LISPowerLaw.MinBetween] at hxy)
      have hanti := (hWxy.anti (s := s ω)).mp hxy
      have hyx : ExcPrec (e ω) (s ω) y.1 x.1 := by simpa [hxz] using hyz
      exact False.elim (hanti hyx)
    · have hWxy := hwf x y (by
        intro h
        rw [h] at hxy
        simp [LISPowerLaw.ExcPrec, LISPowerLaw.MinBetween] at hxy)
      have hWyz := hwf y z (by
        intro h
        rw [h] at hyz
        simp [LISPowerLaw.ExcPrec, LISPowerLaw.MinBetween] at hyz)
      exact LISPowerLaw.Setup.W3Perm.Wf.trans_aux hWxy hWyz (hwf x z hxz) hxy hyz

end LISPowerLaw.Proofs.Paper.Lemma21

end
