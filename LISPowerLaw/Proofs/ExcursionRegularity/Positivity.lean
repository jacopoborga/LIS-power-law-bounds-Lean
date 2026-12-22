module

public import LISPowerLaw.Proofs.Regularity.BrownianBridge
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima

/-! Strict positivity of the Vervaat transform and of the excursion in the interior. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

open LISPowerLaw
open LISPowerLaw.Proofs.Regularity

/-- The first minimizer of a continuous path on the unit interval is a global minimizer. -/
theorem firstArgmin_is_global_min (f : C(I, ℝ)) :
    ∀ u : I, f (firstArgmin f) ≤ f u := by
  let M : Set I := {s | ∀ u : I, f s ≤ f u}
  have hclosed : IsClosed M := by
    have hM : M = ⋂ u : I, {s : I | f s ≤ f u} := by
      ext s
      simp [M]
    rw [hM]
    exact isClosed_iInter fun u => isClosed_le f.continuous continuous_const
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set I).Nonempty) f.continuous.continuousOn
  have hne : M.Nonempty := ⟨m, fun u => hm (Set.mem_univ u)⟩
  have hmem : firstArgmin f ∈ M := by
    change sInf M ∈ M
    exact hclosed.csInf_mem hne (OrderBot.bddBelow _) 
  exact hmem

/-- If a Brownian bridge has distinct interior local-minimum values and its zero endpoint is not
a local minimum, then its global minimizer is unique and lies in the interior. -/
theorem bridge_global_min_unique_interior (f : C(I, ℝ))
    (hdistinct : ∀ m n : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      0 < (n : ℝ) → (n : ℝ) < 1 →
      IsLocalMin (fun t : I => f t) m → IsLocalMin (fun t : I => f t) n →
      m ≠ n → f m ≠ f n)
    (hzero : ¬ IsLocalMin (fun t : I => f t) 0) (hend : f 0 = f 1) :
    (0 < (firstArgmin f : ℝ) ∧ (firstArgmin f : ℝ) < 1) ∧
      ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f := by
  let τ : I := firstArgmin f
  have hτmin : ∀ u : I, f τ ≤ f u := firstArgmin_is_global_min f
  have hmin_at_zero (hτ0 : τ = 0) : IsLocalMin (fun t : I => f t) 0 := by
    change ∀ᶠ u : I in 𝓝 (0 : I), f 0 ≤ f u
    apply Filter.Eventually.of_forall
    intro u
    rw [← hτ0]
    exact hτmin u
  have hτne0 : τ ≠ 0 := by
    intro hτ0
    exact hzero (hmin_at_zero hτ0)
  have hτne1 : τ ≠ 1 := by
    intro hτ1
    have hmin0 : ∀ u : I, f 0 ≤ f u := by
      intro u
      calc
        f 0 = f 1 := hend
        _ = f τ := congrArg f hτ1.symm
        _ ≤ f u := hτmin u
    apply hzero
    change ∀ᶠ u : I in 𝓝 (0 : I), f 0 ≤ f u
    exact Filter.Eventually.of_forall hmin0
  have hτpos : 0 < (τ : ℝ) := by
    by_contra h
    have heq : τ = 0 := Subtype.ext (le_antisymm (le_of_not_gt h) τ.2.1)
    exact hτne0 heq
  have hτlt : (τ : ℝ) < 1 := by
    by_contra h
    have heq : τ = 1 := Subtype.ext (le_antisymm τ.2.2 (le_of_not_gt h))
    exact hτne1 heq
  have hτlocal : IsLocalMin (fun t : I => f t) τ := by
    change ∀ᶠ u : I in 𝓝 τ, f τ ≤ f u
    exact Filter.Eventually.of_forall hτmin
  have hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = τ := by
    intro s hs
    have hsne0 : s ≠ 0 := by
      intro hs0
      have hmin0 : IsLocalMin (fun t : I => f t) 0 := by
        change ∀ᶠ u : I in 𝓝 (0 : I), f 0 ≤ f u
        exact Filter.Eventually.of_forall (by simpa [hs0] using hs)
      exact hzero hmin0
    have hsne1 : s ≠ 1 := by
      intro hs1
      have hmin0 : ∀ u : I, f 0 ≤ f u := by
        intro u
        calc
          f 0 = f 1 := hend
          _ = f s := congrArg f hs1.symm
          _ ≤ f u := hs u
      apply hzero
      change ∀ᶠ u : I in 𝓝 (0 : I), f 0 ≤ f u
      exact Filter.Eventually.of_forall hmin0
    have hspos : 0 < (s : ℝ) := by
      by_contra h
      have heq : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt h) s.2.1)
      exact hsne0 heq
    have hslt : (s : ℝ) < 1 := by
      by_contra h
      have heq : s = 1 := Subtype.ext (le_antisymm s.2.2 (le_of_not_gt h))
      exact hsne1 heq
    have hslocal : IsLocalMin (fun t : I => f t) s := by
      change ∀ᶠ u : I in 𝓝 s, f s ≤ f u
      exact Filter.Eventually.of_forall hs
    by_cases hts : τ = s
    · exact hts.symm
    · have hval : f τ = f s := le_antisymm (hτmin s) (hs τ)
      exact False.elim (hdistinct τ s hτpos hτlt hspos hslt hτlocal hslocal hts hval)
  exact ⟨⟨hτpos, hτlt⟩, hunique⟩

/-- Almost every Vervaat transform of a Brownian bridge is positive at every interior time. -/
theorem ae_vervaat_brownianBridge_pos_interior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      0 < LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω) t := by
  filter_upwards [ae_brownianBridge_distinct_local_min_values hW hcont,
    ae_brownianBridge_zero_not_localMin hW hcont,
    ae_bridgePath_endpoints_eq hW hcont] with ω hdistinct hzero hend
  let f : C(I, ℝ) := LISPowerLaw.bridgePath W hcont ω
  let τ : I := firstArgmin f
  have hbridge : ∀ u : I, f τ ≤ f u := firstArgmin_is_global_min f
  have hunique := bridge_global_min_unique_interior f
    (by simpa [f] using hdistinct) (by simpa [f] using hzero) (by simpa [f] using hend)
  intro t ht₀ ht₁
  let s : I := rotateUnitInterval τ t
  have hsfract : (s : ℝ) = Int.fract ((τ : ℝ) + (t : ℝ)) := by
    dsimp [s, rotateUnitInterval]
    exact congrArg Subtype.val (Set.projIcc_of_mem _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hne : s ≠ τ := by
    intro heq
    have hfract : Int.fract ((τ : ℝ) + (t : ℝ)) = (τ : ℝ) := by
      rw [← hsfract]
      exact congrArg Subtype.val heq
    rcases (Int.fract_eq_iff).mp hfract with ⟨_, _, z, hz⟩
    have htint : (t : ℝ) = (z : ℝ) := by linarith
    have ht0z : (0 : ℝ) < (z : ℝ) := by rw [← htint]; exact ht₀
    have ht1z : (z : ℝ) < 1 := by simpa [htint] using ht₁
    have hzpos : 0 < z := by exact_mod_cast ht0z
    have hz1 : z < 1 := by exact_mod_cast ht1z
    have hz0 : z = 0 := by omega
    have : (t : ℝ) = 0 := by rw [htint, hz0]; norm_num
    linarith
  have hstrict : f τ < f s := by
    apply lt_of_le_of_ne (hbridge s)
    intro heq
    have hsmin : ∀ u : I, f s ≤ f u := by
      intro u
      calc
        f s = f τ := heq.symm
        _ ≤ f u := hbridge u
    exact hne (hunique.2 s hsmin)
  have hvalue : LISPowerLaw.vervaat f t = f s - f τ := by
    simp [LISPowerLaw.vervaat, f, τ, s, rotateUnitInterval]
  rw [hvalue]
  linarith

/-- A countable path-space formulation of strict positivity on the open unit interval. -/
def HasPositiveRationalIntervalInfs (f : C(I, ℝ)) : Prop :=
  ∀ p q : ℚ, 0 < p ∧ p < q ∧ q < 1 → 0 < rationalIntervalInfTotal f p q

/-- The rational-interval formulation of interior positivity is measurable in path space. -/
theorem measurableSet_hasPositiveRationalIntervalInfs :
    MeasurableSet {f : C(I, ℝ) | HasPositiveRationalIntervalInfs f} := by
  rw [show {f : C(I, ℝ) | HasPositiveRationalIntervalInfs f} =
      ⋂ p : ℚ, ⋂ q : ℚ,
        {f | 0 < p ∧ p < q ∧ q < 1 → 0 < rationalIntervalInfTotal f p q} by
        ext f
        simp [HasPositiveRationalIntervalInfs]]
  apply MeasurableSet.iInter
  intro p
  apply MeasurableSet.iInter
  intro q
  by_cases hvalid : 0 < p ∧ p < q ∧ q < 1
  · rw [show {f : C(I, ℝ) | 0 < p ∧ p < q ∧ q < 1 →
        0 < rationalIntervalInfTotal f p q} =
      {f | 0 < rationalIntervalInfTotal f p q} by
        ext f
        simp [hvalid]]
    exact measurableSet_lt measurable_const (measurable_rationalIntervalInfTotal p q)
  · rw [show {f : C(I, ℝ) | 0 < p ∧ p < q ∧ q < 1 →
        0 < rationalIntervalInfTotal f p q} = Set.univ by
        ext f
        simp [hvalid]]
    exact MeasurableSet.univ

/-- Every strictly positive continuous path has positive infimum on each compact rational
subinterval of the open unit interval. -/
theorem hasPositiveRationalIntervalInfs_of_pos (f : C(I, ℝ))
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t) :
    HasPositiveRationalIntervalInfs f := by
  intro p q hpq
  have hp : (0 : ℝ) < p := by exact_mod_cast hpq.1
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq.2.1
  have hq : (q : ℝ) < 1 := by exact_mod_cast hpq.2.2
  have hp0 : 0 ≤ p := le_of_lt hpq.1
  have hq0 : 0 ≤ q := le_trans hp0 hpq.2.1.le
  have hq1 : q ≤ 1 := le_of_lt hpq.2.2
  have hpq' : p ≤ q := hpq.2.1.le
  have hvalid : 0 ≤ p ∧ 0 ≤ q ∧ q ≤ 1 ∧ p ≤ q := ⟨hp0, hq0, hq1, hpq'⟩
  obtain ⟨u, hu⟩ := exists_attained_rationalIntervalInf f p q hp0 hq0 hq1 hpq'
  let t : I := nnrealUnitPoint u.1 (by
    have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
    exact_mod_cast huq.trans (le_of_lt hq))
  have htpos : 0 < (t : ℝ) := by
    have hpu : (p : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast u.2.1
    dsimp [t, nnrealUnitPoint]
    linarith
  have htlt : (t : ℝ) < 1 := by
    have huq : (u.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast u.2.2
    dsimp [t, nnrealUnitPoint]
    linarith
  have hpos_t := hpos t htpos htlt
  have htotal : rationalIntervalInfTotal f p q =
      continuousRationalIntervalInf f p q hp0 hq0 hq1 hpq' := by
    simp [rationalIntervalInfTotal, hvalid]
  rw [htotal, hu.1]
  exact hpos_t

/-- Positive rational interval infima force positivity at every interior time. -/
theorem pos_of_hasPositiveRationalIntervalInfs (f : C(I, ℝ))
    (hpos : HasPositiveRationalIntervalInfs f) :
    ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t := by
  intro t ht₀ ht₁
  obtain ⟨p, hp₀, hpt⟩ := exists_rat_btwn ht₀
  obtain ⟨q, htq, hq₁⟩ := exists_rat_btwn ht₁
  have hptR : (p : ℝ) < (t : ℝ) := by exact_mod_cast hpt
  have htqR : (t : ℝ) < (q : ℝ) := by exact_mod_cast htq
  have hpqR : (p : ℝ) < (q : ℝ) := lt_trans hptR htqR
  have hpq : p < q := by exact_mod_cast hpqR
  have hpqPos : (0 : ℝ) < p := hp₀
  have hpqLt : (q : ℝ) < 1 := hq₁
  have hp : (0 : ℚ) < p := by exact_mod_cast hpqPos
  have hq : q < (1 : ℚ) := by exact_mod_cast hpqLt
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
  have hp0 : 0 ≤ p := le_of_lt hp
  have hq0 : 0 ≤ q := le_trans hp0 (by exact_mod_cast hpq.le)
  have hq1 : q ≤ 1 := le_of_lt hq
  have hpq' : p ≤ q := hpq.le
  have htotalPos := hpos p q ⟨hp, hpq, hq⟩
  have hvalid : 0 ≤ p ∧ 0 ≤ q ∧ q ≤ 1 ∧ p ≤ q := ⟨hp0, hq0, hq1, hpq'⟩
  have htotal : rationalIntervalInfTotal f p q =
      continuousRationalIntervalInf f p q hp0 hq0 hq1 hpq' := by
    simp [rationalIntervalInfTotal, hvalid]
  have htqR : (t : ℝ) ≤ (q : ℝ) := by exact_mod_cast htq.le
  have hptR : (p : ℝ) ≤ (t : ℝ) := by exact_mod_cast hpt.le
  let tNN : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
  have htNNupper : tNN ≤ 1 := by exact_mod_cast t.2.2
  let a : ℝ≥0 := rationalEndpointNNReal p hp0
  let b : ℝ≥0 := rationalEndpointNNReal q hq0
  have hat : a ≤ tNN := by exact_mod_cast hptR
  have htb : tNN ≤ b := by exact_mod_cast htqR
  let tK : Set.Icc a b := ⟨tNN, ⟨hat, htb⟩⟩
  have hpoint : nnrealUnitPoint tK.1 htNNupper = t := by
    apply Subtype.ext
    rfl
  obtain ⟨u, hu⟩ := exists_attained_rationalIntervalInf f p q hp0 hq0 hq1 hpq'
  have hinf_le : continuousRationalIntervalInf f p q hp0 hq0 hq1 hpq' ≤
      f (nnrealUnitPoint tK.1 (by
        have htq' : (tK.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast tK.2.2
        exact_mod_cast htq'.trans (le_of_lt hpqLt))) := by
    rw [hu.1]
    exact hu.2 tK
  have hle : continuousRationalIntervalInf f p q hp0 hq0 hq1 hpq' ≤ f t := by
    calc
      continuousRationalIntervalInf f p q hp0 hq0 hq1 hpq' ≤
          f (nnrealUnitPoint tK.1 (by
            have htq' : (tK.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast tK.2.2
            exact_mod_cast htq'.trans (le_of_lt hpqLt))) := hinf_le
      _ = f t := congrArg f hpoint
  have hcontinuousPos : 0 < continuousRationalIntervalInf f p q hp0 hq0 hq1 hpq' := by
    rw [← htotal]
    exact htotalPos
  exact lt_of_lt_of_le hcontinuousPos hle

/-- Almost every Brownian excursion is strictly positive at every interior time. The event is
written using compact rational interval minima so it transfers through the Vervaat-law identity. -/
theorem ae_pos_interior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < e ω t := by
  rcases he with ⟨Ω', mΩ', P', W, hWcont, hP, hP', hW, heRaw, hVraw, hlaw⟩
  let V : Ω' → I → ℝ := fun ω =>
    LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hWcont ω)
  have hVcont : ∀ᵐ ω ∂P', Continuous (V ω) := by
    simpa [V] using ae_continuous_vervaat_bridge hW hWcont
  have hVpos : ∀ᵐ ω ∂P', ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < V ω t := by
    simpa [V] using ae_vervaat_brownianBridge_pos_interior hW hWcont
  obtain ⟨v, hv, hvEq⟩ := exists_measurable_continuous_path_version hVraw hVcont
  have hVgood : ∀ᵐ ω ∂P', HasPositiveRationalIntervalInfs (v ω) := by
    filter_upwards [hVpos, hVcont, hvEq] with ω hpos hcontω heqω
    let Vc : C(I, ℝ) := ⟨V ω, hcontω⟩
    have hpath : v ω = Vc := by
      apply ContinuousMap.ext
      intro t
      exact congrFun heqω t
    apply hasPositiveRationalIntervalInfs_of_pos
    intro t ht₀ ht₁
    have hpos' := hpos t ht₀ ht₁
    rw [hpath]
    simpa [Vc] using hpos'
  have heC : Measurable e := measurable_continuous_sample he_meas
  have hrawlaw : P.map (fun ω => (e ω : I → ℝ)) =
      P'.map (fun ω => (v ω : I → ℝ)) := by
    calc
      P.map (fun ω => (e ω : I → ℝ)) = P'.map V := hlaw
      _ = P'.map (fun ω => (v ω : I → ℝ)) :=
        Measure.map_congr (Filter.EventuallyEq.symm hvEq)
  have heqLaw := @map_eq_of_raw_path_map_eq Ω Ω' inferInstance mΩ' P P' hP hP'
    e v heC.aemeasurable hv.aemeasurable hrawlaw
  let A : Set C(I, ℝ) := {f | ¬ HasPositiveRationalIntervalInfs f}
  have hA : MeasurableSet A := by
    have hgood : MeasurableSet {f : C(I, ℝ) | HasPositiveRationalIntervalInfs f} :=
      measurableSet_hasPositiveRationalIntervalInfs
    change MeasurableSet ({f : C(I, ℝ) | HasPositiveRationalIntervalInfs f}ᶜ)
    exact MeasurableSet.compl hgood
  have hzero : P' {ω | v ω ∈ A} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hVgood] with ω hω
    simpa [A] using hω
  have htrans := ae_not_mem_of_map_eq_of_measure_zero
    heC.aemeasurable hv.aemeasurable heqLaw hA hzero
  filter_upwards [htrans] with ω hω
  apply pos_of_hasPositiveRationalIntervalInfs (e ω)
  simpa [A] using hω

end LISPowerLaw.Proofs.ExcursionRegularity

end
