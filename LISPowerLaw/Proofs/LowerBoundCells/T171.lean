module

public import LISPowerLaw.Proofs.LowerBoundCells.T169
public import LISPowerLaw.Proofs.LowerBoundCells.T172
public import LISPowerLaw.Proofs.CellMeasurability.PositiveSplitGate

/-! Continuity from above for the infinite positive-split-height events. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.CellMeasurability
open scoped unitInterval ENNReal NNReal

/-- Lower cutoffs include every candidate included by a larger cutoff, so their split heights do not
increase. -/
theorem positiveSplitHeight_antitone_cutoff {f : C(I, ℝ)} {s : ℕ → Sign} {t : I}
    {δ₁ δ₂ : Set.Ioi (0 : ℝ)} (hδ : (δ₂ : ℝ) ≤ (δ₁ : ℝ)) :
    positiveSplitHeight f s t δ₂ ≤ positiveSplitHeight f s t δ₁ := by
  unfold positiveSplitHeight
  apply le_iInf
  intro h
  apply le_iInf
  intro hh₁
  rcases hh₁ with ⟨hhpos, hbranch, hgap, hF, hhalf⟩
  have hh₂ : 0 < h ∧ h ∈ branchingHeights f s Sign.plus ∧
      (δ₂ : ℝ) ≤ taggedFragmentLengthLeft f t h - taggedFragmentLength f t h ∧
      (δ₂ : ℝ) ≤ taggedFragmentLength f t h ∧ 1 / 2 < taggedFragmentLength f t h :=
    ⟨hhpos, hbranch, le_trans hδ hgap, le_trans hδ hF, hhalf⟩
  exact iInf_le_of_le h (iInf_le_of_le hh₂ le_rfl)

private noncomputable def reciprocalCutoff (n : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨1 / ((n : ℝ) + 1), one_div_pos.mpr (by positivity)⟩

private theorem reciprocalCutoff_antitone {i j : ℕ} (hij : i ≤ j) :
    (reciprocalCutoff j : ℝ) ≤ reciprocalCutoff i := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hij 1

/-- The gate T171, verbatim: the probability that `H(δ)` is infinite can be made arbitrarily
small by choosing a deterministic positive cutoff. -/
theorem clm3_H_finite (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) :
    ∀ ε' : ℝ, 0 < ε' → ∃ δ : Set.Ioi (0 : ℝ),
      P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ = ⊤} ≤ ENNReal.ofReal ε' := by
  classical
  let A (n : ℕ) : Set Ω :=
    {ω | positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff n) = ⊤}
  have hAmeas (n : ℕ) : NullMeasurableSet (A n) P := by
    obtain ⟨g, hg, htrace⟩ := (positiveSplit_measurable (reciprocalCutoff n)).1
    let E : Ω → I → ℝ := fun ω t => e ω t
    let G : Ω → EReal := fun ω => g (E ω, s ω, T ω)
    have hEprod : AEMeasurable E P := (measurable_pi_iff.mpr he_meas).aemeasurable
    have hbase : AEMeasurable (fun ω => (E ω, s ω, T ω)) P :=
      hEprod.prodMk (hs.aemeasurable.prodMk hT.aemeasurable)
    have hG : AEMeasurable G P := hg.comp_aemeasurable hbase
    have hEq : G =ᵐ[P] fun ω =>
        positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff n) := by
      filter_upwards [] with ω
      exact htrace (e ω) (s ω) (T ω)
    have hH : AEMeasurable (fun ω =>
        positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff n)) P := hG.congr hEq
    exact hH.nullMeasurableSet_preimage (measurableSet_singleton ⊤)
  have hAanti : Antitone A := by
    intro i j hij ω hω
    have hmono := positiveSplitHeight_antitone_cutoff (f := e ω) (s := s ω) (t := T ω)
      (reciprocalCutoff_antitone hij)
    have htopj : positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff j) = ⊤ := by
      simpa [A] using hω
    rw [htopj] at hmono
    have htop : (⊤ : EReal) ≤ positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff i) := by
      exact hmono
    exact le_antisymm le_top htop
  have hplus := clm3_positive_sign_choice p hp0 hp1 P e s T he_meas he hs hes hT hTind
  have hInterAE : ∀ᵐ ω ∂P, ω ∉ ⋂ n, A n := by
    filter_upwards [hplus] with ω hω
    intro hall
    rcases hω with ⟨h, hhpos, hbranch, hgap, hhalf⟩
    have hF : 0 < taggedFragmentLength (e ω) (T ω) h := by linarith
    let d : ℝ := min (taggedFragmentLengthLeft (e ω) (T ω) h -
      taggedFragmentLength (e ω) (T ω) h) (taggedFragmentLength (e ω) (T ω) h)
    have hd : 0 < d := by
      dsimp [d]
      exact lt_min (sub_pos.mpr hgap) hF
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    have hn' : 1 < (n : ℝ) * d := (div_lt_iff₀ hd).1 hn
    have hδd : (reciprocalCutoff n : ℝ) ≤ d := by
      apply (div_le_iff₀ (by positivity)).2
      change 1 ≤ d * ((n : ℝ) + 1)
      nlinarith
    have hcand : 0 < h ∧ h ∈ branchingHeights (e ω) (s ω) Sign.plus ∧
        (reciprocalCutoff n : ℝ) ≤ taggedFragmentLengthLeft (e ω) (T ω) h -
          taggedFragmentLength (e ω) (T ω) h ∧
        (reciprocalCutoff n : ℝ) ≤ taggedFragmentLength (e ω) (T ω) h ∧
        1 / 2 < taggedFragmentLength (e ω) (T ω) h := by
      refine ⟨hhpos, hbranch, ?_, ?_, hhalf⟩
      · exact le_trans hδd (min_le_left _ _)
      · exact le_trans hδd (min_le_right _ _)
    have hHle : positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff n) ≤ (h : EReal) := by
      unfold positiveSplitHeight
      exact iInf_le_of_le h (iInf_le_of_le hcand le_rfl)
    have hA : positiveSplitHeight (e ω) (s ω) (T ω) (reciprocalCutoff n) = ⊤ :=
      Set.mem_iInter.mp hall n
    rw [hA] at hHle
    simp at hHle
  have hInterNull : P (⋂ n, A n) = 0 := by
    have hnull := (ae_iff).mp hInterAE
    have hset : {ω | ∀ n, ω ∈ A n} = ⋂ n, A n := by
      ext ω
      simp
    rw [← hset]
    simpa using hnull
  have hlim : Tendsto (fun n => P (A n)) atTop (𝓝 (P (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop hAmeas hAanti ⟨0, measure_ne_top P _⟩
  intro ε' hε'
  have hε : 0 < ENNReal.ofReal ε' := ENNReal.ofReal_pos.mpr hε'
  have hneigh : Set.Iio (ENNReal.ofReal ε') ∈ 𝓝 (P (⋂ n, A n)) := by
    rw [hInterNull]
    exact Iio_mem_nhds hε
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
    (hlim.eventually hneigh)
  refine ⟨reciprocalCutoff n, ?_⟩
  simpa [A, hInterNull] using (le_of_lt (hn n (le_refl n)))

end LISPowerLaw.Proofs.LowerBoundCells

end
