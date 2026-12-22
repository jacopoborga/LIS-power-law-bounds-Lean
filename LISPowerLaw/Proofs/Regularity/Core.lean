module

public import Mathlib
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint

/-! Deterministic consequences of the path properties in Lemma 2.1(a). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.Regularity

open LISPowerLaw

/-- If the nonregular set of a continuous path is null, almost every ordered pair of times has
both coordinates regular. This is the product-measure step used in the excursion minimum theorem. -/
theorem ae_pair_regular_of_volume_not_isRegularPoint (f : C(I, ℝ))
    (hbad : volume {t : I | ¬ IsRegularPoint f t} = 0) :
    ∀ᵐ q : I × I ∂(volume : Measure (I × I)),
      IsRegularPoint f q.1 ∧ IsRegularPoint f q.2 := by
  have hreg : ∀ᵐ t : I ∂(volume : Measure I), IsRegularPoint f t := by
    rw [ae_iff]
    exact hbad
  have hset : MeasurableSet {q : I × I |
      IsRegularPoint f q.1 ∧ IsRegularPoint f q.2} := by
    exact (measurableSet_isRegularPoint f).preimage measurable_fst |>.inter
      ((measurableSet_isRegularPoint f).preimage measurable_snd)
  change ∀ᵐ q : I × I ∂(volume : Measure I).prod (volume : Measure I),
    IsRegularPoint f q.1 ∧ IsRegularPoint f q.2
  apply (Measure.ae_prod_iff_ae_ae hset).2
  filter_upwards [hreg] with x hx
  filter_upwards [hreg] with y hy
  exact ⟨hx, hy⟩

/-- The path properties needed in Lemma 2.1(c): interior local minima are strict, and distinct
interior local minima have different heights. Local minima use the subspace topology on `I`. -/
def HasStrictDistinctInteriorLocalMinima (f : C(I, ℝ)) : Prop :=
  (∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
    IsLocalMin (fun t : I => f t) m →
      ∃ ε : ℝ, 0 < ε ∧ ∀ u : I, dist (u : ℝ) (m : ℝ) < ε → u ≠ m → f m < f u) ∧
  (∀ m n : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
    0 < (n : ℝ) → (n : ℝ) < 1 →
    IsLocalMin (fun t : I => f t) m → IsLocalMin (fun t : I => f t) n →
    m ≠ n → f m ≠ f n)

/-- If distinct interior local minima have distinct heights, then every interior local minimum is
strict: a non-strict one would give a second equal-height local minimum arbitrarily close to it. -/
theorem strict_of_distinct_local_min_values (f : C(I, ℝ))
    (hdistinct : ∀ m n : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      0 < (n : ℝ) → (n : ℝ) < 1 →
      IsLocalMin (fun t : I => f t) m → IsLocalMin (fun t : I => f t) n →
      m ≠ n → f m ≠ f n)
    {m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : I, dist (u : ℝ) (m : ℝ) < ε → u ≠ m → f m < f u := by
  change ∀ᶠ u : I in 𝓝 m, f m ≤ f u at hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmin
  have hstrict : ∃ ε : ℝ, 0 < ε ∧
      ∀ u : I, dist (u : ℝ) (m : ℝ) < ε → u ≠ m → f m < f u := by
    by_contra h
    push Not at h
    let ρ : ℝ := min (r / 2) (min ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρr : ρ < r := by
      have := min_le_left (r / 2) (min ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))
      nlinarith [hr]
    have hρm : ρ < (m : ℝ) := by
      have := (min_le_right (r / 2) (min ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))).trans
        (min_le_left ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))
      nlinarith [hm₀]
    have hρone : ρ < 1 - (m : ℝ) := by
      have := (min_le_right (r / 2) (min ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))).trans
        (min_le_right ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))
      nlinarith [hm₁]
    obtain ⟨u, hum, hun, hnot⟩ := h ρ hρ
    have humr : (u : I) ∈ Metric.ball m r := by
      apply Metric.mem_ball.mpr
      have hsubtype : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
      rw [hsubtype]
      exact hum.trans hρr
    have hle : f m ≤ f u := hball humr
    have heq : f m = f u := le_antisymm hle hnot
    have hδ : 0 < r - dist (u : ℝ) (m : ℝ) := by linarith
    have hsub : Metric.ball (u : ℝ) (r - dist (u : ℝ) (m : ℝ)) ⊆
        Metric.ball (m : ℝ) r := by
      intro v hv
      have hv' : dist v (u : ℝ) < r - dist (u : ℝ) (m : ℝ) := by
        simpa [Metric.mem_ball] using hv
      apply Metric.mem_ball.mpr
      calc
        dist v (m : ℝ) ≤ dist v (u : ℝ) + dist (u : ℝ) (m : ℝ) := dist_triangle _ _ _
        _ = dist (u : ℝ) (m : ℝ) + dist v (u : ℝ) := by rw [add_comm]
        _ < dist (u : ℝ) (m : ℝ) + (r - dist (u : ℝ) (m : ℝ)) :=
          by nlinarith [hv']
        _ = r := by ring
    have huloc : IsLocalMin (fun t : I => f t) u := by
      change ∀ᶠ v : I in 𝓝 u, f u ≤ f v
      apply Filter.mem_of_superset (Metric.ball_mem_nhds u hδ) ?_
      intro v hv
      have hvball : (v : ℝ) ∈ Metric.ball (m : ℝ) r := hsub hv
      change f u ≤ f v
      have := hball (Metric.mem_ball.mpr hvball)
      rw [← heq]
      exact this
    have humReal : |(u : ℝ) - (m : ℝ)| < ρ := by
      simpa [Real.dist_eq] using hum
    rcases abs_lt.mp humReal with ⟨humlo, humhi⟩
    have hu₀ : 0 < (u : ℝ) := by linarith
    have hu₁ : (u : ℝ) < 1 := by linarith
    have hminne : f m ≠ f u := hdistinct m u hm₀ hm₁ hu₀ hu₁ hmin huloc (Ne.symm hun)
    exact hminne heq
  rcases hstrict with ⟨ε, hε, hεstrict⟩
  exact ⟨ε, hε, hεstrict⟩

/-- The two properties in `HasStrictDistinctInteriorLocalMinima` reduce to distinct local-minimum
values: distinctness already forces every interior local minimum to be strict. -/
theorem hasStrictDistinctInteriorLocalMinima_of_distinctValues (f : C(I, ℝ))
    (hdistinct : ∀ m n : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      0 < (n : ℝ) → (n : ℝ) < 1 →
      IsLocalMin (fun t : I => f t) m → IsLocalMin (fun t : I => f t) n →
      m ≠ n → f m ≠ f n) :
    HasStrictDistinctInteriorLocalMinima f := by
  refine ⟨?_, hdistinct⟩
  intro m hm₀ hm₁ hmin
  exact strict_of_distinct_local_min_values f hdistinct hm₀ hm₁ hmin

/-- If `x` and `y` are regular and interior local minima of `f` are strict with distinct values,
then `f` has a unique strict minimum between `x` and `y`. -/
theorem uniqueMin_of_isRegularPoint (f : C(I, ℝ))
    (hprop : HasStrictDistinctInteriorLocalMinima f) {x y : I}
    (hxy : x < y) (hx : IsRegularPoint f x) (hy : IsRegularPoint f y) :
    ∃ m : I, x < m ∧ m < y ∧
      (∀ u : I, x ≤ u → u ≤ y → u ≠ m → f m < f u) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ u : I, dist (u : ℝ) (m : ℝ) < ε → u ≠ m → f m < f u := by
  obtain ⟨m, hmxy, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hxy.le) f.continuous.continuousOn
  have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
  have hmx : x < m := by
    by_contra h
    have hmx' : m = x := le_antisymm (le_of_not_gt h) hmxy.1
    subst m
    obtain ⟨t, hxt, htx, htf⟩ := (hx ((y : ℝ) - x) (sub_pos.mpr hxyR)).2
    have htyR : (t : ℝ) < y := by convert htx using 1; ring
    have hty : t ≤ y := by exact_mod_cast htyR.le
    exact (not_lt_of_ge (hmin ⟨le_of_lt hxt, hty⟩)) htf
  have hmy : m < y := by
    by_contra h
    have hmy' : m = y := le_antisymm hmxy.2 (le_of_not_gt h)
    subst m
    obtain ⟨t, hty, hyt, htf⟩ := (hy ((y : ℝ) - x) (sub_pos.mpr hxyR)).1
    have htxR : (x : ℝ) < t := by convert hty using 1; ring
    have htx : x ≤ t := by exact_mod_cast htxR.le
    exact (not_lt_of_ge (hmin ⟨htx, le_of_lt hyt⟩)) htf
  have hloc (z : I) (hzx : x < z) (hzy : z < y)
      (hzm : IsMinOn (fun t : I => f t) (Set.Icc x y) z) :
      IsLocalMin (fun t : I => f t) z := by
    apply hzm.isLocalMin (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hzx, hzy⟩) ?_)
    intro t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hm_in : 0 < (m : ℝ) ∧ (m : ℝ) < 1 := by
    constructor
    · have hmxR : (x : ℝ) < m := by exact_mod_cast hmx
      linarith [x.2.1, hmxR]
    · have hmyR : (m : ℝ) < y := by exact_mod_cast hmy
      linarith [y.2.2, hmyR]
  have hlocm := hloc m hmx hmy hmin
  obtain ⟨ε, hε, hstrict⟩ := hprop.1 m hm_in.1 hm_in.2 hlocm
  refine ⟨m, hmx, hmy, ?_, ⟨ε, hε, hstrict⟩⟩
  intro u hxu huy hun
  by_contra hlt
  have hfu : f m = f u := le_antisymm (hmin ⟨hxu, huy⟩) (le_of_not_gt hlt)
  have hminu : IsMinOn (fun t : I => f t) (Set.Icc x y) u := by
    intro t ht
    change f u ≤ f t
    rw [← hfu]
    exact hmin ht
  have hux : x < u := by
    by_contra h
    have hux' : u = x := le_antisymm (le_of_not_gt h) hxu
    subst u
    obtain ⟨t, hxt, hty, htf⟩ := (hx ((y : ℝ) - x) (sub_pos.mpr hxyR)).2
    have htyR : (t : ℝ) < y := by convert hty using 1; ring
    have hle := hminu ⟨le_of_lt hxt, le_of_lt (by exact_mod_cast htyR)⟩
    exact (not_lt_of_ge hle) htf
  have huy' : u < y := by
    by_contra h
    have huy'' : u = y := le_antisymm huy (not_lt.mp h)
    subst u
    obtain ⟨t, htx, hty, htf⟩ := (hy ((y : ℝ) - x) (sub_pos.mpr hxyR)).1
    have htxR : (x : ℝ) < t := by convert htx using 1; ring
    have hle := hminu ⟨le_of_lt (by exact_mod_cast htxR), le_of_lt hty⟩
    exact (not_lt_of_ge hle) htf
  have hxuR : (x : ℝ) ≤ u := by exact_mod_cast hxu
  have huyR : (u : ℝ) ≤ y := by exact_mod_cast huy
  have hu_in : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    have huxR : (x : ℝ) < u := by exact_mod_cast hux
    have huy'R : (u : ℝ) < y := by exact_mod_cast huy'
    constructor <;> linarith [x.2.1, y.2.2, huxR, huy'R]
  have hmxR : (x : ℝ) < m := by exact_mod_cast hmx
  have hmyR : (m : ℝ) < y := by exact_mod_cast hmy
  have huloc := hloc u hux huy' hminu
  have hnot_eq := hprop.2 m u hm_in.1 hm_in.2 hu_in.1 hu_in.2 hlocm huloc (Ne.symm hun)
  exact hnot_eq hfu

/-- The main minimum assertion follows from pathwise nullity of the nonregular set and the
strict-distinct local-minimum property. This is the deterministic-measure assembly used by the
Brownian-excursion export. -/
theorem ae_uniqueMin_of_ae_path_properties {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} {P : Measure Ω}
    (hreg : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0)
    (hprops : ∀ᵐ ω ∂P, HasStrictDistinctInteriorLocalMinima (e ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 < q.2 →
      ∃ m : I, q.1 < m ∧ m < q.2 ∧
        ∀ u : I, q.1 ≤ u → u ≤ q.2 → u ≠ m → e ω m < e ω u := by
  filter_upwards [hreg, hprops] with ω hregular hproperties
  filter_upwards [ae_pair_regular_of_volume_not_isRegularPoint (e ω) hregular]
    with q hq hxy
  obtain ⟨m, hxm, hmy, hglobal, _hstrict⟩ :=
    uniqueMin_of_isRegularPoint (e ω) hproperties hxy hq.1 hq.2
  exact ⟨m, hxm, hmy, hglobal⟩

end LISPowerLaw.Proofs.Regularity

end
